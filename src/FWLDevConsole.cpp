#include "FWLDevConsole.h"

#include "FloatingWindows/FWLIntegration.h"
#include "FWLMacroBrowser.h"
#include "FlyWithLua.h"
#include "FlyWithLuaImGui.h"
#include "FWLSkunkCrafts.h"
#include "FWLWindowChrome.h"
#include "ImgWindow.h"
#include "contrib/imgee.h"
#include "contrib/DynaXPLM/dyna_XPLMDataAccess.h"
#include "imgui_internal.h"

#include <XPLMDataAccess.h>
#include <XPLMDisplay.h>
#include <XPLMMenus.h>
#include <XPLMProcessing.h>
#include <XPLMUtilities.h>

#include <algorithm>
#include <cctype>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <deque>
#include <filesystem>
#include <iomanip>
#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

namespace flywithlua {

// Defined in FlyWithLua.cpp
extern int DevModeCheckedPosition;
extern int DevConsoleCheckedPosition;
extern int dev_console_auto_open_on_error;
extern bool ReadAllQuarantinedScriptFiles();

namespace devcon {
namespace {

constexpr size_t kMaxLogEntries = 2500;
constexpr size_t kMaxReplHistory = 100;
constexpr double kQuarantineScanIntervalSec = 1.5;
constexpr const char* kReplHistoryFilePath = "./Resources/plugins/FlyWithLua/dev_console_history.txt";
constexpr size_t kMaxAcCandidates = 40;

enum class AcKind {
    None = 0,
    ColonCmd,
    DataRef,
    LuaMember,
    LuaGlobal
};

struct AcCandidate {
    std::string text;
    std::string badge;
    int         rank = 0;       // 0 = exact-case prefix, 1 = ci prefix, 2 = ci substring
    int         matchStart = 0; // byte offset in text where query matched
    int         matchLen = 0;   // byte length of matched segment
    bool        isTable = false;
    bool        isWritable = false;
};

struct AcQueryContext {
    AcKind                   kind = AcKind::None;
    int                      tokenStart = 0;
    int                      tokenEnd = 0;
    std::string              query;
    std::vector<std::string> tableChain;
    bool                     isMethodCall = false;
};

struct CachedDataRefEntry {
    std::string name;
    std::string lowerName;
    std::string badge;
    bool        writable = false;
};

std::vector<CachedDataRefEntry> gDataRefAcCache;
bool gDataRefAcCacheLoaded = false;

void InvalidateDataRefAcCache() {
    gDataRefAcCache.clear();
    gDataRefAcCacheLoaded = false;
}

std::string ToLowerAscii(const std::string& s) {
    std::string out = s;
    for (char& c : out) {
        c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
    }
    return out;
}

bool IsLuaIdentChar(char c) {
    const unsigned char uc = static_cast<unsigned char>(c);
    return (std::isalnum(uc) != 0) || (c == '_');
}

bool IsDataRefPathChar(char c) {
    const unsigned char uc = static_cast<unsigned char>(c);
    return (std::isalnum(uc) != 0) || c == '_' || c == '/' || c == '-' || c == '.';
}

std::string FormatDataRefTypeBadge(XPLMDataTypeID t, bool writable) {
    std::string b;
    if ((t & xplmType_Data) != 0) b = "str";
    else if ((t & xplmType_FloatArray) != 0) b = "f[]";
    else if ((t & xplmType_IntArray) != 0) b = "i[]";
    else if ((t & xplmType_Double) != 0) b = "dbl";
    else if ((t & xplmType_Float) != 0) b = "flt";
    else if ((t & xplmType_Int) != 0) b = "int";
    else b = "dr";
    if (writable) {
        b += " W";
    }
    return b;
}

void EnsureDataRefAcCacheLoaded() {
    if (gDataRefAcCacheLoaded) {
        return;
    }
    gDataRefAcCacheLoaded = true;
    if (!dyna::Has400() || !dyna::Has_XPLMCountDataRefs() || !dyna::Has_XPLMGetDataRefsByIndex() || !dyna::Has_XPLMGetDataRefInfo()) {
        return;
    }
    const int total = dyna::XPLMCountDataRefs();
    if (total <= 0) {
        return;
    }
    gDataRefAcCache.reserve(static_cast<size_t>(total));
    constexpr int kChunk = 512;
    std::vector<XPLMDataRef> refs(static_cast<size_t>(kChunk));
    for (int offset = 0; offset < total; offset += kChunk) {
        const int want = std::min(kChunk, total - offset);
        dyna::XPLMGetDataRefsByIndex(offset, want, refs.data());
        for (int i = 0; i < want; ++i) {
            if (refs[static_cast<size_t>(i)] == nullptr) continue;
            dyna::XPLMDataRefInfo_t info{};
            if (!dyna::GetDataRefInfoSafe(refs[static_cast<size_t>(i)], &info)) continue;
            if (info.name == nullptr || info.name[0] == '\0') continue;
            CachedDataRefEntry e;
            e.name = info.name;
            e.lowerName = ToLowerAscii(e.name);
            e.writable = (info.writable != 0);
            e.badge = FormatDataRefTypeBadge(info.type, e.writable);
            gDataRefAcCache.push_back(std::move(e));
        }
    }
}

AcQueryContext ParseAutocompleteContext(const char* buf, int cursorPos, bool forced) {
    AcQueryContext ctx;
    if (buf == nullptr) {
        return ctx;
    }
    const int bufLen = static_cast<int>(std::strlen(buf));
    if (cursorPos < 0) cursorPos = 0;
    if (cursorPos > bufLen) cursorPos = bufLen;

    // Find start of current line
    int lineStart = cursorPos;
    while (lineStart > 0 && buf[lineStart - 1] != '\n') {
        --lineStart;
    }

    // 1. Check if cursor is inside an open string literal on the current line
    char openQuote = '\0';
    int quotePos = -1;
    for (int i = lineStart; i < cursorPos; ++i) {
        const char ch = buf[i];
        if (openQuote != '\0') {
            if (ch == '\\' && i + 1 < cursorPos) {
                ++i; // skip escaped char
                continue;
            }
            if (ch == openQuote) {
                openQuote = '\0';
                quotePos = -1;
            }
        } else if (ch == '"' || ch == '\'') {
            openQuote = ch;
            quotePos = i;
        }
    }
    if (openQuote != '\0' && quotePos >= lineStart) {
        const int start = quotePos + 1;
        const std::string inner(buf + start, static_cast<size_t>(cursorPos - start));
        const bool hasSlash = (inner.find('/') != std::string::npos);
        const bool looksLikeDr = hasSlash || (forced && inner.size() >= 2 &&
            std::all_of(inner.begin(), inner.end(), [](char c) { return IsDataRefPathChar(c); }));
        if (looksLikeDr && (forced || inner.size() >= 3)) {
            ctx.kind = AcKind::DataRef;
            ctx.tokenStart = start;
            ctx.tokenEnd = cursorPos;
            ctx.query = inner;
        }
        return ctx;
    }

    // 2. Console :command on first line
    if (lineStart == 0) {
        int ws = 0;
        while (ws < cursorPos && (buf[ws] == ' ' || buf[ws] == '\t')) ++ws;
        if (ws < cursorPos && buf[ws] == ':') {
            bool hasSpaceAfter = false;
            for (int i = ws + 1; i < cursorPos; ++i) {
                if (buf[i] == ' ' || buf[i] == '\t') {
                    hasSpaceAfter = true;
                    break;
                }
            }
            if (!hasSpaceAfter) {
                ctx.kind = AcKind::ColonCmd;
                ctx.tokenStart = ws;
                ctx.tokenEnd = cursorPos;
                ctx.query.assign(buf + ws, static_cast<size_t>(cursorPos - ws));
                return ctx;
            }
        }

        // 3. Bare DataRef inspection path on first line (e.g. sim/flightmodel/pos)
        if (ws < cursorPos && buf[ws] != '=') {
            bool allPathChars = true;
            bool hasSlash = false;
            for (int i = ws; i < cursorPos; ++i) {
                if (!IsDataRefPathChar(buf[i])) {
                    allPathChars = false;
                    break;
                }
                if (buf[i] == '/') hasSlash = true;
            }
            if (allPathChars && hasSlash && (forced || (cursorPos - ws) >= 3)) {
                ctx.kind = AcKind::DataRef;
                ctx.tokenStart = ws;
                ctx.tokenEnd = cursorPos;
                ctx.query.assign(buf + ws, static_cast<size_t>(cursorPos - ws));
                return ctx;
            }
        }
    }

    // 4. Lua identifier or nested table chain (a.b.c or a:b)
    int identStart = cursorPos;
    while (identStart > lineStart && IsLuaIdentChar(buf[identStart - 1])) {
        --identStart;
    }
    const std::string ident(buf + identStart, static_cast<size_t>(cursorPos - identStart));

    if (identStart > lineStart && (buf[identStart - 1] == '.' || buf[identStart - 1] == ':')) {
        const bool isMethodSep = (buf[identStart - 1] == ':');
        // Walk backward to gather dot-separated table chain before the separator
        std::vector<std::string> revChain;
        int pos = identStart - 1;
        while (pos > lineStart && (buf[pos] == '.' || buf[pos] == ':')) {
            const int segEnd = pos;
            int segStart = segEnd;
            while (segStart > lineStart && IsLuaIdentChar(buf[segStart - 1])) {
                --segStart;
            }
            if (segStart == segEnd) {
                revChain.clear();
                break;
            }
            revChain.emplace_back(buf + segStart, static_cast<size_t>(segEnd - segStart));
            pos = segStart - 1;
            if (pos >= lineStart && buf[pos] != '.') {
                break;
            }
        }
        if (!revChain.empty()) {
            std::reverse(revChain.begin(), revChain.end());
            ctx.kind = AcKind::LuaMember;
            ctx.tokenStart = identStart;
            ctx.tokenEnd = cursorPos;
            ctx.query = ident;
            ctx.tableChain = std::move(revChain);
            ctx.isMethodCall = isMethodSep;
            return ctx;
        }
    }

    // Global Lua identifier: auto-open at 2+ chars (and non-digit start), or 1+ char when forced via Tab
    if (!ident.empty() && !std::isdigit(static_cast<unsigned char>(ident[0]))) {
        if (forced || ident.size() >= 2) {
            ctx.kind = AcKind::LuaGlobal;
            ctx.tokenStart = identStart;
            ctx.tokenEnd = cursorPos;
            ctx.query = ident;
        }
    }
    return ctx;
}

bool TryScoreCandidate(
    const std::string& text,
    const std::string& lowerText,
    const std::string& query,
    const std::string& lowerQuery,
    bool allowSubstring,
    int& outRank,
    int& outMatchStart,
    int& outMatchLen) {
    if (query.empty()) {
        outRank = 0;
        outMatchStart = 0;
        outMatchLen = 0;
        return true;
    }
    if (text.size() >= query.size() && text.compare(0, query.size(), query) == 0) {
        outRank = 0;
        outMatchStart = 0;
        outMatchLen = static_cast<int>(query.size());
        return true;
    }
    if (lowerText.size() >= lowerQuery.size() && lowerText.compare(0, lowerQuery.size(), lowerQuery) == 0) {
        outRank = 1;
        outMatchStart = 0;
        outMatchLen = static_cast<int>(lowerQuery.size());
        return true;
    }
    if (allowSubstring && lowerQuery.size() >= 3) {
        const size_t pos = lowerText.find(lowerQuery);
        if (pos != std::string::npos) {
            outRank = 2;
            outMatchStart = static_cast<int>(pos);
            outMatchLen = static_cast<int>(lowerQuery.size());
            return true;
        }
    }
    return false;
}

const char* LuaTypeBadge(int luaType) {
    switch (luaType) {
        case LUA_TFUNCTION: return "fn";
        case LUA_TTABLE:    return "tbl";
        case LUA_TNUMBER:   return "num";
        case LUA_TSTRING:   return "str";
        case LUA_TBOOLEAN:  return "bool";
        case LUA_TUSERDATA:
        case LUA_TLIGHTUSERDATA: return "ud";
        default:            return "val";
    }
}

// Safely check if a Lua value at `idx` is callable (function, or has a metatable `__call` entry)
// without executing any Lua code. Leaves the Lua stack unchanged.
bool IsLuaValueCallable(lua_State* L, int idx) {
    if (lua_type(L, idx) == LUA_TFUNCTION) {
        return true;
    }
    if (!lua_getmetatable(L, idx)) {
        return false;
    }
    lua_pushliteral(L, "__call");
    lua_rawget(L, -2);
    const bool callable = !lua_isnil(L, -1);
    lua_pop(L, 2); // pop __call value + metatable
    return callable;
}

// Safely resolve a string field `key` on the Lua object at `objIdx`, following raw table keys
// and table-only metatable `__index` chains (up to 4 hops, cycle-safe, never invoking `__index`
// functions). On success, pushes the resolved value onto the stack and returns true.
bool SafeResolveLuaField(lua_State* L, int objIdx, const std::string& key) {
    constexpr int kMaxMetaDepth = 4;
    lua_pushvalue(L, objIdx);
    std::vector<const void*> visited;
    visited.reserve(kMaxMetaDepth + 1);

    for (int depth = 0; depth <= kMaxMetaDepth; ++depth) {
        if (lua_istable(L, -1)) {
            const void* ptr = lua_topointer(L, -1);
            if (std::find(visited.begin(), visited.end(), ptr) != visited.end()) {
                lua_pop(L, 1);
                return false;
            }
            visited.push_back(ptr);

            lua_pushlstring(L, key.c_str(), key.size());
            lua_rawget(L, -2);
            if (!lua_isnil(L, -1)) {
                lua_remove(L, -2); // drop table, keep resolved value
                return true;
            }
            lua_pop(L, 1); // pop nil
        }

        if (!lua_getmetatable(L, -1)) {
            lua_pop(L, 1);
            return false;
        }
        lua_pushliteral(L, "__index");
        lua_rawget(L, -2);
        lua_remove(L, -2); // pop metatable
        lua_remove(L, -2); // pop previous object

        if (!lua_istable(L, -1)) {
            lua_pop(L, 1);
            return false;
        }
    }
    lua_pop(L, 1);
    return false;
}

void CollectLuaTableMembers(
    lua_State* L,
    int tableIdx,
    const AcQueryContext& ctx,
    const std::string& lowerQuery,
    bool showLeadingUnderscore,
    std::unordered_set<std::string>& seenKeys,
    std::vector<AcCandidate>& out) {
    if (tableIdx < 0) {
        tableIdx = lua_gettop(L) + 1 + tableIdx;
    }
    lua_pushnil(L);
    while (lua_next(L, tableIdx) != 0) {
        if (lua_type(L, -2) == LUA_TSTRING) {
            size_t keyLen = 0;
            const char* keyStr = lua_tolstring(L, -2, &keyLen);
            if (keyStr != nullptr && keyLen > 0) {
                if (showLeadingUnderscore || keyStr[0] != '_') {
                    const std::string key(keyStr, keyLen);
                    if (seenKeys.insert(key).second) {
                        if (!ctx.isMethodCall || IsLuaValueCallable(L, -1)) {
                            const std::string lowerKey = ToLowerAscii(key);
                            int rank = 0, mStart = 0, mLen = 0;
                            if (TryScoreCandidate(key, lowerKey, ctx.query, lowerQuery, true, rank, mStart, mLen)) {
                                const int valType = lua_type(L, -1);
                                out.push_back(AcCandidate{
                                    key,
                                    LuaTypeBadge(valType),
                                    rank,
                                    mStart,
                                    mLen,
                                    (valType == LUA_TTABLE),
                                    false
                                });
                            }
                        }
                    }
                }
            }
        }
        lua_pop(L, 1); // pop value, keep key
    }
}

void CollectAutocompleteCandidates(
    const AcQueryContext& ctx,
    bool forced,
    std::vector<AcCandidate>& out) {
    out.clear();
    if (ctx.kind == AcKind::None) {
        return;
    }
    const std::string lowerQuery = ToLowerAscii(ctx.query);

    if (ctx.kind == AcKind::ColonCmd) {
        static const char* kColonCmds[] = {
            ":help", ":manual", ":reload", ":qt", ":quarantine", ":clear", ":cls"
        };
        for (const char* cmd : kColonCmds) {
            const std::string text(cmd);
            int rank = 0, mStart = 0, mLen = 0;
            if (TryScoreCandidate(text, ToLowerAscii(text), ctx.query, lowerQuery, false, rank, mStart, mLen)) {
                out.push_back(AcCandidate{text, "cmd", rank, mStart, mLen, false, false});
            }
        }
    } else if (ctx.kind == AcKind::DataRef) {
        EnsureDataRefAcCacheLoaded();
        for (const auto& dr : gDataRefAcCache) {
            int rank = 0, mStart = 0, mLen = 0;
            if (TryScoreCandidate(dr.name, dr.lowerName, ctx.query, lowerQuery, true, rank, mStart, mLen)) {
                out.push_back(AcCandidate{dr.name, dr.badge, rank, mStart, mLen, false, dr.writable});
            }
        }
    } else if (ctx.kind == AcKind::LuaMember || ctx.kind == AcKind::LuaGlobal) {
        lua_State* L = flywithlua::FWLLua;
        if (L != nullptr && flywithlua::LuaIsRunning) {
            const int savedTop = lua_gettop(L);
            lua_pushvalue(L, LUA_GLOBALSINDEX);
            bool validObj = lua_istable(L, -1);

            if (ctx.kind == AcKind::LuaMember) {
                for (const std::string& seg : ctx.tableChain) {
                    if (!validObj) break;
                    if (!SafeResolveLuaField(L, -1, seg)) {
                        validObj = false;
                        break;
                    }
                    lua_remove(L, -2); // drop parent, keep resolved child
                    validObj = !lua_isnil(L, -1);
                }
            }

            if (validObj) {
                const bool showLeadingUnderscore = (!ctx.query.empty() && ctx.query[0] == '_');
                std::unordered_set<std::string> seenKeys;
                std::vector<const void*> visitedTables;
                constexpr int kMaxMetaDepth = 4;

                // Walk own table (if table) + table-only metatable `__index` chain (handles
                // LuiGee window handles, LuaSocket/LuaXML objects, Lua strings, OOP tables, etc.)
                lua_pushvalue(L, -1);
                for (int depth = 0; depth <= kMaxMetaDepth; ++depth) {
                    if (lua_istable(L, -1)) {
                        const void* ptr = lua_topointer(L, -1);
                        if (std::find(visitedTables.begin(), visitedTables.end(), ptr) != visitedTables.end()) {
                            break;
                        }
                        visitedTables.push_back(ptr);
                        CollectLuaTableMembers(L, -1, ctx, lowerQuery, showLeadingUnderscore, seenKeys, out);
                    }
                    if (!lua_getmetatable(L, -1)) {
                        break;
                    }
                    lua_pushliteral(L, "__index");
                    lua_rawget(L, -2);
                    lua_remove(L, -2); // pop metatable
                    lua_remove(L, -2); // pop previous object
                    if (!lua_istable(L, -1)) {
                        break;
                    }
                }
            }
            lua_settop(L, savedTop);
        }

        if (ctx.kind == AcKind::LuaGlobal) {
            static const char* kLuaKeywords[] = {
                "and", "break", "do", "else", "elseif", "end", "false", "for",
                "function", "if", "in", "local", "nil", "not", "or", "repeat",
                "return", "then", "true", "until", "while"
            };
            for (const char* kw : kLuaKeywords) {
                const std::string text(kw);
                int rank = 0, mStart = 0, mLen = 0;
                if (TryScoreCandidate(text, text, ctx.query, lowerQuery, false, rank, mStart, mLen)) {
                    out.push_back(AcCandidate{text, "kw", rank, mStart, mLen, false, false});
                }
            }
        }
    }

    std::sort(out.begin(), out.end(), [](const AcCandidate& a, const AcCandidate& b) {
        if (a.rank != b.rank) return a.rank < b.rank;
        const std::string la = ToLowerAscii(a.text);
        const std::string lb = ToLowerAscii(b.text);
        if (la != lb) return la < lb;
        return a.text < b.text;
    });

    // Deduplicate identical names (e.g., if a global matched a keyword)
    out.erase(
        std::unique(out.begin(), out.end(), [](const AcCandidate& a, const AcCandidate& b) {
            return a.text == b.text;
        }),
        out.end());

    // If not forced and the user already typed the exact sole match, close politely
    if (!forced && out.size() == 1 && out[0].text == ctx.query) {
        out.clear();
        return;
    }

    if (out.size() > kMaxAcCandidates) {
        out.resize(kMaxAcCandidates);
    }
}

std::string EscapeHistoryLine(const std::string& raw) {
    std::string out;
    out.reserve(raw.size() + 8);
    for (char c : raw) {
        if (c == '\\') out += "\\\\";
        else if (c == '\n') out += "\\n";
        else if (c == '\r') continue;
        else out.push_back(c);
    }
    return out;
}

std::string UnescapeHistoryLine(const std::string& escaped) {
    std::string out;
    out.reserve(escaped.size());
    for (size_t i = 0; i < escaped.size(); ++i) {
        if (escaped[i] == '\\' && i + 1 < escaped.size()) {
            char next = escaped[i + 1];
            if (next == 'n') {
                out.push_back('\n');
                ++i;
                continue;
            }
            if (next == '\\') {
                out.push_back('\\');
                ++i;
                continue;
            }
        }
        out.push_back(escaped[i]);
    }
    return out;
}

std::string CollapseNewlinesToSpaces(const std::string& s) {
    std::string out;
    out.reserve(s.size());
    bool prevSpace = false;
    bool skipIndent = false;
    for (char c : s) {
        if (c == '\n' || c == '\r') {
            if (!prevSpace) {
                out.push_back(' ');
                prevSpace = true;
            }
            skipIndent = true;
        } else if (skipIndent && (c == ' ' || c == '\t')) {
            continue;
        } else {
            skipIndent = false;
            out.push_back(c);
            prevSpace = (c == ' ');
        }
    }
    return out;
}

void LoadReplHistoryFromDisk(std::vector<std::string>& history) {
    history.clear();
    std::ifstream ifs(kReplHistoryFilePath, std::ios::in);
    if (ifs) {
        std::string line;
        while (std::getline(ifs, line)) {
            if (!line.empty() && line.back() == '\r') line.pop_back();
            std::string decoded = UnescapeHistoryLine(line);
            if (!decoded.empty()) {
                history.push_back(std::move(decoded));
                if (history.size() > kMaxReplHistory) {
                    history.erase(history.begin());
                }
            }
        }
    }
    // If no saved history exists yet (e.g. fresh install or wiped plugin folder),
    // seed with safe, runnable starter examples so users can immediately explore
    // Up/Down / mouse-wheel / VR-thumbstick history recall out of the box.
    if (history.empty()) {
        history = {
            ":help",
            ":qt",
            "print(\"Hello from FlyWithLua Dev Console!\")",
            "sim/aircraft/view/acf_descrip",
            "sim/flightmodel2/gear/on_ground[0]",
            "sim/time/total_running_time_sec",
            "=math.floor(get(\"sim/cockpit2/gauges/indicators/altitude_ft_pilot\")) .. \" ft\"",
            "=string.format(\"FPS: %.1f\", 1.0 / get(\"sim/time/framerate_period\"))",
        };
    }
}

void SaveReplHistoryToDisk(const std::vector<std::string>& history) {
    std::ofstream ofs(kReplHistoryFilePath, std::ios::out | std::ios::trunc);
    if (!ofs) return;
    for (const auto& item : history) {
        if (!item.empty()) {
            ofs << EscapeHistoryLine(item) << "\n";
        }
    }
}

enum class LogSeverity {
    Info = 0,
    Warning,
    Error,
    ReplInput,
    ReplOutput,
    Divider
};

struct LogEntry {
    std::string timestamp;
    std::string text;
    std::string plainText;
    LogSeverity severity = LogSeverity::Info;
    bool        styled   = false;
};

std::string StripStyledXmlTags(const std::string& input) {
    std::string out;
    out.reserve(input.size());
    size_t i = 0;
    const size_t n = input.size();
    while (i < n) {
        if (input[i] == '<' && i + 1 < n) {
            const unsigned char next = static_cast<unsigned char>(input[i + 1]);
            if (std::isalpha(next) || next == '/') {
                size_t closePos = input.find('>', i + 1);
                if (closePos != std::string::npos) {
                    i = closePos + 1;
                    continue;
                }
            }
        }
        out.push_back(input[i]);
        ++i;
    }
    return out;
}

const std::string& EntryPlainText(const LogEntry& e) {
    return e.styled ? e.plainText : e.text;
}

enum class PendingAction {
    None = 0,
    ReturnQuarantined,
    WriteDebugFile,
    StopLua,
    ResumeLua,
    OpenReferenceManual
};

enum class PendingScriptAction {
    None = 0,
    OpenOrFocus,
    CloseWindows,
    RunCommand,
    ApplySessionChanges,
    SkipAndReload,
    RunSkippedOnce,
    UnskipAndLoad,
    UnskipAndOpen,
    ClearAllSkippedAndLoad
};

// Shared console state (protected by gLogMutex for log buffer; UI/flight-loop
// fields live on the X-Plane main thread).
std::mutex gLogMutex;
std::deque<LogEntry> gEntries;
size_t gErrorCount = 0;
size_t gWarningCount = 0;
uint64_t gLogGeneration = 0;
bool gPendingAutoOpen = false;
bool gSuppressAutoOpen = false;
bool gStoppedByUser = false;

PendingAction gPendingAction = PendingAction::None;
PendingScriptAction gPendingScriptAction = PendingScriptAction::None;
std::string gPendingScriptKey;
std::vector<std::string> gPendingScriptsToSkip;
std::vector<std::string> gPendingScriptsToEnable;
std::vector<std::string> gPendingPersistSkipKeys;
bool gWantReopenScriptsPopover = false;
bool gReopenScriptsPopoverNextFrame = false;
std::string gPendingReplCommand;
char gPersistedSearchBuf[128] = {};

std::vector<std::string> gQuarantinedFiles;
double gLastQuarantineScanTime = -100.0;

// RAII guard so constructing an ImgWindow never leaks GImGui changes.
struct ScopedRestoreImGuiContext {
    ImGuiContext* prev;
    ScopedRestoreImGuiContext() : prev(ImGui::GetCurrentContext()) {}
    ~ScopedRestoreImGuiContext() {
        if (prev != nullptr && ImGui::GetCurrentContext() != prev) {
            ImGui::SetCurrentContext(prev);
        }
    }
};

std::string CurrentLocalTimestamp() {
    std::time_t now = std::time(nullptr);
    std::tm tmBuf{};
#if defined(_WIN32)
    localtime_s(&tmBuf, &now);
#else
    localtime_r(&now, &tmBuf);
#endif
    char buf[16];
    std::snprintf(buf, sizeof(buf), "%02d:%02d:%02d",
                  tmBuf.tm_hour, tmBuf.tm_min, tmBuf.tm_sec);
    return std::string(buf);
}

std::string Trim(const std::string& s) {
    size_t first = s.find_first_not_of(" \t\r\n");
    if (first == std::string::npos) {
        return "";
    }
    size_t last = s.find_last_not_of(" \t\r\n");
    return s.substr(first, last - first + 1);
}

bool ContainsCaseInsensitive(const std::string& haystack, const std::string& needle) {
    if (needle.empty()) {
        return true;
    }
    auto it = std::search(
        haystack.begin(), haystack.end(),
        needle.begin(), needle.end(),
        [](char a, char b) {
            return std::tolower(static_cast<unsigned char>(a)) ==
                   std::tolower(static_cast<unsigned char>(b));
        });
    return it != haystack.end();
}

LogSeverity ClassifyMessage(const std::string& msg) {
    if (ContainsCaseInsensitive(msg, "FlyWithLua Error:") ||
        ContainsCaseInsensitive(msg, "Lua stopped!") ||
        ContainsCaseInsensitive(msg, "stack traceback:") ||
        ContainsCaseInsensitive(msg, "Moved Bad Script to") ||
        ContainsCaseInsensitive(msg, "attempt to ") ||
        ContainsCaseInsensitive(msg, "syntax error")) {
        return LogSeverity::Error;
    }
    if (ContainsCaseInsensitive(msg, "FlyWithLua Warning:") ||
        ContainsCaseInsensitive(msg, "Warning:") ||
        ContainsCaseInsensitive(msg, "has been quarantined") ||
        ContainsCaseInsensitive(msg, "have been quarantined")) {
        return LogSeverity::Warning;
    }
    return LogSeverity::Info;
}

void AppendEntryInternal(const std::string& text, LogSeverity severity, bool allowAutoOpen, bool styled = false) {
    std::string cleaned = text;
    while (!cleaned.empty() && (cleaned.back() == '\n' || cleaned.back() == '\r')) {
        cleaned.pop_back();
    }
    if (cleaned.empty()) {
        return;
    }

    std::lock_guard<std::mutex> lock(gLogMutex);
    if (gEntries.size() >= kMaxLogEntries) {
        const LogSeverity evicted = gEntries.front().severity;
        if (evicted == LogSeverity::Error && gErrorCount > 0) {
            --gErrorCount;
        } else if (evicted == LogSeverity::Warning && gWarningCount > 0) {
            --gWarningCount;
        }
        gEntries.pop_front();
    }

    LogEntry entry;
    entry.timestamp = CurrentLocalTimestamp();
    entry.text = std::move(cleaned);
    entry.styled = styled;
    if (styled) {
        entry.plainText = StripStyledXmlTags(entry.text);
    }
    entry.severity = severity;

    if (severity == LogSeverity::Error) {
        ++gErrorCount;
    } else if (severity == LogSeverity::Warning) {
        ++gWarningCount;
    }

    gEntries.push_back(std::move(entry));
    ++gLogGeneration;

    if (allowAutoOpen &&
        !gSuppressAutoOpen &&
        severity == LogSeverity::Error &&
        flywithlua::dev_console_auto_open_on_error != 0) {
        gPendingAutoOpen = true;
    }
}

void AppendMultilineInternal(const std::string& text, LogSeverity severity, bool allowAutoOpen, bool styled = false) {
    std::istringstream iss(text);
    std::string line;
    bool any = false;
    while (std::getline(iss, line)) {
        if (!line.empty() && line.back() == '\r') {
            line.pop_back();
        }
        if (!line.empty()) {
            AppendEntryInternal(line, severity, allowAutoOpen, styled);
            any = true;
        }
    }
    if (!any && !text.empty()) {
        AppendEntryInternal(text, severity, allowAutoOpen, styled);
    }
}

void ClearEntriesInternal() {
    std::lock_guard<std::mutex> lock(gLogMutex);
    gEntries.clear();
    gErrorCount = 0;
    gWarningCount = 0;
    ++gLogGeneration;
}

void RefreshQuarantinedFiles(bool force) {
    double now = static_cast<double>(XPLMGetElapsedTime());
    if (!force && (now - gLastQuarantineScanTime) < kQuarantineScanIntervalSec) {
        return;
    }
    gLastQuarantineScanTime = now;
    // Share the engine's exact 1-level subfolder + valid-script-extension discovery rules
    // (.lua / .fwl / .lua64) so Console counts & lists match ReadAllQuarantinedScriptFiles 1-for-1.
    gQuarantinedFiles = flywithlua::GetQuarantinedScriptPaths();
}

void SyncDeveloperModeMenu() {
    if (flywithlua::FlyWithLuaMenuId != nullptr && flywithlua::DevModeCheckedPosition >= 0) {
        XPLMCheckMenuItem(
            flywithlua::FlyWithLuaMenuId,
            flywithlua::DevModeCheckedPosition,
            flywithlua::developer_mode != 0 ? xplm_Menu_Checked : xplm_Menu_Unchecked);
    }
}

// ----------------------------------------------------------------------------
// Protected Lua REPL & Direct XPLM DataRef Inspector
// ----------------------------------------------------------------------------

bool LooksLikeDataRefPath(const std::string& expr) {
    if (expr.empty() || expr.find('/') == std::string::npos) {
        return false;
    }
    for (unsigned char c : expr) {
        if (std::isspace(c) || c == '"' || c == '\'' || c == '(' || c == ')' ||
            c == '=' || c == '+' || c == '*' || c == ';') {
            return false;
        }
    }
    return true;
}

bool SplitDataRefIndex(const std::string& expr, std::string& outBase, int& outIndex) {
    outBase = expr;
    outIndex = -1;
    if (expr.size() < 4 || expr.back() != ']') {
        return false;
    }
    const size_t openPos = expr.rfind('[');
    if (openPos == std::string::npos || openPos == 0 || openPos + 1 >= expr.size() - 1) {
        return false;
    }
    for (size_t i = openPos + 1; i < expr.size() - 1; ++i) {
        if (!std::isdigit(static_cast<unsigned char>(expr[i]))) {
            return false;
        }
    }
    outBase = expr.substr(0, openPos);
    outIndex = std::atoi(expr.c_str() + openPos + 1);
    return true;
}

bool TryInspectDataRef(const std::string& rawExpr) {
    auto findDrCaseInsensitive = [](std::string& name) -> XPLMDataRef {
        XPLMDataRef found = XPLMFindDataRef(name.c_str());
        if (found != nullptr) {
            return found;
        }
        // Fallback for X-Plane's VR virtual keyboard auto-capitalizing the first letter (e.g. "Sim/...")
        std::string lower = ToLowerAscii(name);
        if (lower != name) {
            found = XPLMFindDataRef(lower.c_str());
            if (found != nullptr) {
                name = std::move(lower);
                return found;
            }
        }
        return nullptr;
    };

    std::string drName = rawExpr;
    int arrayIndex = -1;
    XPLMDataRef dr = findDrCaseInsensitive(drName);
    if (dr == nullptr) {
        std::string baseName;
        int parsedIdx = -1;
        if (SplitDataRefIndex(rawExpr, baseName, parsedIdx)) {
            dr = findDrCaseInsensitive(baseName);
            if (dr != nullptr) {
                drName = baseName;
                arrayIndex = parsedIdx;
            }
        }
    }
    if (dr == nullptr) {
        return false;
    }

    XPLMDataTypeID types = XPLMGetDataRefTypes(dr);
    bool writable = (XPLMCanWriteDataRef(dr) != 0);
    std::ostringstream oss;
    oss << drName;
    if (arrayIndex >= 0) {
        oss << "[" << arrayIndex << "]";
    }
    oss << " [" << (writable ? "rw" : "ro") << "] = ";

    bool first = true;
    auto sep = [&]() {
        if (!first) oss << " | ";
        first = false;
    };

    if (arrayIndex >= 0) {
        bool handledArray = false;
        if ((types & xplmType_IntArray) != 0) {
            handledArray = true;
            int count = XPLMGetDatavi(dr, nullptr, 0, 0);
            sep();
            if (arrayIndex < count) {
                int val = 0;
                XPLMGetDatavi(dr, &val, arrayIndex, 1);
                oss << "int(" << val << ") [len=" << count << "]";
            } else {
                oss << "<index " << arrayIndex << " out of range; len=" << count << ">";
            }
        }
        if ((types & xplmType_FloatArray) != 0) {
            handledArray = true;
            int count = XPLMGetDatavf(dr, nullptr, 0, 0);
            sep();
            if (arrayIndex < count) {
                float val = 0.0f;
                XPLMGetDatavf(dr, &val, arrayIndex, 1);
                oss << "float(" << std::setprecision(6) << val << ") [len=" << count << "]";
            } else {
                oss << "<index " << arrayIndex << " out of range; len=" << count << ">";
            }
        }
        if ((types & xplmType_Data) != 0) {
            handledArray = true;
            int count = XPLMGetDatab(dr, nullptr, 0, 0);
            sep();
            if (arrayIndex < count) {
                unsigned char b = 0;
                XPLMGetDatab(dr, &b, arrayIndex, 1);
                char hexBuf[16];
                std::snprintf(hexBuf, sizeof(hexBuf), "0x%02X", static_cast<unsigned int>(b));
                oss << "byte(" << static_cast<int>(b) << " / " << hexBuf;
                if (b >= 32 && b <= 126) {
                    oss << " '" << static_cast<char>(b) << "'";
                }
                oss << ") [len=" << count << "]";
            } else {
                oss << "<index " << arrayIndex << " out of range; len=" << count << ">";
            }
        }
        if (handledArray) {
            AppendEntryInternal(oss.str(), LogSeverity::ReplOutput, false);
            return true;
        }
    }

    if ((types & xplmType_Int) != 0) {
        sep();
        oss << "int(" << XPLMGetDatai(dr) << ")";
    }
    if ((types & xplmType_Float) != 0) {
        sep();
        oss << "float(" << std::setprecision(6) << XPLMGetDataf(dr) << ")";
    }
    if ((types & xplmType_Double) != 0) {
        sep();
        oss << "double(" << std::setprecision(9) << XPLMGetDatad(dr) << ")";
    }
    if ((types & xplmType_IntArray) != 0) {
        int count = XPLMGetDatavi(dr, nullptr, 0, 0);
        int show = std::min(count, 8);
        std::vector<int> vals(static_cast<size_t>(std::max(show, 0)));
        if (show > 0) {
            XPLMGetDatavi(dr, vals.data(), 0, show);
        }
        sep();
        oss << "int[" << count << "]={";
        for (int i = 0; i < show; ++i) {
            if (i > 0) oss << ", ";
            oss << vals[static_cast<size_t>(i)];
        }
        if (count > show) oss << ", ...";
        oss << "}";
    }
    if ((types & xplmType_FloatArray) != 0) {
        int count = XPLMGetDatavf(dr, nullptr, 0, 0);
        int show = std::min(count, 8);
        std::vector<float> vals(static_cast<size_t>(std::max(show, 0)));
        if (show > 0) {
            XPLMGetDatavf(dr, vals.data(), 0, show);
        }
        sep();
        oss << "float[" << count << "]={";
        for (int i = 0; i < show; ++i) {
            if (i > 0) oss << ", ";
            oss << std::setprecision(5) << vals[static_cast<size_t>(i)];
        }
        if (count > show) oss << ", ...";
        oss << "}";
    }
    if ((types & xplmType_Data) != 0) {
        int count = XPLMGetDatab(dr, nullptr, 0, 0);
        int show = std::min(count, 256);
        std::vector<char> bytes(static_cast<size_t>(std::max(show, 0)) + 1, '\0');
        if (show > 0) {
            XPLMGetDatab(dr, bytes.data(), 0, show);
        }
        // Extract printable C-string prefix if present
        std::string str;
        bool printable = true;
        for (int i = 0; i < show && bytes[static_cast<size_t>(i)] != '\0'; ++i) {
            unsigned char ch = static_cast<unsigned char>(bytes[static_cast<size_t>(i)]);
            if (ch < 32 || ch > 126) {
                printable = false;
                break;
            }
            str.push_back(static_cast<char>(ch));
        }
        sep();
        if (printable) {
            oss << "byte[" << count << "]=\"" << str << "\"";
        } else {
            oss << "byte[" << count << "]=<binary>";
        }
    }
    if (first) {
        oss << "<unknown type>";
    }
    if (arrayIndex >= 0) {
        oss << " (scalar; ignored [" << arrayIndex << "])";
    }

    AppendEntryInternal(oss.str(), LogSeverity::ReplOutput, false);
    return true;
}

std::string FormatLuaValue(lua_State* L, int idx, int depth) {
    int absIdx = (idx < 0) ? (lua_gettop(L) + idx + 1) : idx;
    int t = lua_type(L, absIdx);
    switch (t) {
        case LUA_TNIL:
            return "nil";
        case LUA_TBOOLEAN:
            return lua_toboolean(L, absIdx) ? "true" : "false";
        case LUA_TNUMBER: {
            double num = lua_tonumber(L, absIdx);
            char buf[64];
            if (std::floor(num) == num && std::fabs(num) < 1e15) {
                std::snprintf(buf, sizeof(buf), "%.0f", num);
            } else {
                std::snprintf(buf, sizeof(buf), "%.10g", num);
            }
            return std::string(buf);
        }
        case LUA_TSTRING: {
            size_t len = 0;
            const char* s = lua_tolstring(L, absIdx, &len);
            if (!s) return "\"\"";
            if (depth == 0) {
                return std::string(s, len);
            }
            std::string quoted = "\"";
            for (size_t i = 0; i < len && i < 80; ++i) {
                char c = s[i];
                if (c == '\n') quoted += "\\n";
                else if (c == '\r') quoted += "\\r";
                else if (c == '\t') quoted += "\\t";
                else if (c == '"') quoted += "\\\"";
                else quoted.push_back(c);
            }
            if (len > 80) quoted += "...";
            quoted += "\"";
            return quoted;
        }
        case LUA_TTABLE: {
            if (depth >= 1) {
                char buf[64];
                std::snprintf(buf, sizeof(buf), "table(%p)", lua_topointer(L, absIdx));
                return std::string(buf);
            }
            std::ostringstream oss;
            oss << "{ ";
            constexpr int kMaxPreviewEntries = 24;
            int shown = 0;
            bool truncated = false;
            lua_pushnil(L);
            while (lua_next(L, absIdx) != 0) {
                if (shown >= kMaxPreviewEntries) {
                    truncated = true;
                    lua_pop(L, 2);
                    break;
                }
                if (shown > 0) {
                    oss << ", ";
                }
                std::string kStr = FormatLuaValue(L, -2, depth + 1);
                std::string vStr = FormatLuaValue(L, -1, depth + 1);
                oss << kStr << "=" << vStr;
                lua_pop(L, 1);
                ++shown;
            }
            if (truncated) {
                oss << ", ...";
            }
            oss << (shown > 0 ? " }" : "}");
            return oss.str();
        }
        default: {
            char buf[96];
            std::snprintf(buf, sizeof(buf), "%s(%p)", lua_typename(L, t), lua_topointer(L, absIdx));
            return std::string(buf);
        }
    }
}

int ReplLuaPrintCapture(lua_State* L) {
    int n = lua_gettop(L);
    std::ostringstream oss;
    lua_getglobal(L, "tostring");
    for (int i = 1; i <= n; ++i) {
        if (i > 1) {
            oss << "\t";
        }
        lua_pushvalue(L, -1); // tostring
        lua_pushvalue(L, i);
        if (lua_pcall(L, 1, 1, 0) == 0) {
            const char* s = lua_tostring(L, -1);
            oss << (s ? s : "nil");
        } else {
            oss << "<tostring error>";
        }
        lua_pop(L, 1);
    }
    lua_pop(L, 1); // pop tostring
    AppendMultilineInternal(oss.str(), LogSeverity::ReplOutput, false);
    return 0;
}

int ReplTracebackHandler(lua_State* L) {
    const char* msg = lua_tostring(L, 1);
    if (!msg) {
        if (luaL_callmeta(L, 1, "__tostring") && lua_type(L, -1) == LUA_TSTRING) {
            return 1;
        }
        msg = "(error object is not a string)";
    }
    lua_getglobal(L, "debug");
    if (lua_istable(L, -1)) {
        lua_getfield(L, -1, "traceback");
        if (lua_isfunction(L, -1)) {
            lua_pushstring(L, msg);
            lua_pushinteger(L, 2);
            if (lua_pcall(L, 2, 1, 0) == 0) {
                lua_remove(L, -2); // remove debug table
                return 1;
            }
            lua_pop(L, 1);
        }
    }
    lua_pop(L, 1);
    lua_pushstring(L, msg);
    return 1;
}

void PrintReplHelp() {
    AppendEntryInternal("Interactive Lua Prompt Commands & Shortcuts:", LogSeverity::ReplOutput, false);
    AppendEntryInternal("  =<expr>         Evaluate & pretty-print a Lua expression (e.g. =SCREEN_WIDTH, =1+2)", LogSeverity::ReplOutput, false);
    AppendEntryInternal("  path/to/dr[i]   Inspect any DataRef or array element (with or without =; works even if Lua is halted)", LogSeverity::ReplOutput, false);
    AppendEntryInternal("  <lua code>      Run any protected Lua statement (print() outputs directly here)", LogSeverity::ReplOutput, false);
    AppendEntryInternal("  run_script(p)   Safely run a script once per session (relative to FlyWithLua/ or full path; 2nd arg true forces re-run)", LogSeverity::ReplOutput, false);
    AppendEntryInternal("  :reload         Reload all Lua scripts cleanly", LogSeverity::ReplOutput, false);
    AppendEntryInternal("  :manual         Open the built-in FlyWithLua Reference Manual", LogSeverity::ReplOutput, false);
    AppendEntryInternal("  :qt             List scripts currently in Scripts (Quarantine)/", LogSeverity::ReplOutput, false);
    AppendEntryInternal("  :clear          Clear the console log buffer", LogSeverity::ReplOutput, false);
    AppendEntryInternal("  :help           Show this help message", LogSeverity::ReplOutput, false);
}

std::string StripReplPromptPrefix(const std::string& raw) {
    std::string s = Trim(raw);
    if (s.rfind("> ", 0) == 0) {
        return Trim(s.substr(2));
    }
    if (s.rfind("lua> ", 0) == 0) {
        return Trim(s.substr(5));
    }
    if (s.rfind("halted> ", 0) == 0) {
        return Trim(s.substr(8));
    }
    return s;
}

void ExecuteReplCommand(const std::string& rawCmd) {
    std::string cmd = StripReplPromptPrefix(rawCmd);
    if (cmd.empty()) {
        return;
    }

    AppendEntryInternal("> " + cmd, LogSeverity::ReplInput, false);

    // Built-in meta-commands (case-insensitive -- X-Plane's VR virtual keyboard auto-capitalizes
    // typed words like ":Qt" / ":Help" / "Clear" -- and work even if Lua is halted)
    const std::string cmdLower = ToLowerAscii(cmd);
    if (cmdLower == ":help" || cmdLower == "help" || cmdLower == "?") {
        PrintReplHelp();
        return;
    }
    if (cmdLower == ":clear" || cmdLower == ":cls") {
        ClearEntriesInternal();
        return;
    }
    if (cmdLower == ":reload") {
        XPLMCommandOnce(flywithlua::MyReloadScriptsCommand);
        return;
    }
    if (cmdLower == ":manual" || cmdLower == ":ref" || cmdLower == ":docs") {
        gPendingAction = PendingAction::OpenReferenceManual;
        AppendEntryInternal("Opening FlyWithLua Reference Manual...", LogSeverity::ReplOutput, false);
        return;
    }
    if (cmdLower == ":qt" || cmdLower == ":quarantine") {
        RefreshQuarantinedFiles(true);
        if (gQuarantinedFiles.empty()) {
            AppendEntryInternal("Scripts (Quarantine)/ is empty.", LogSeverity::ReplOutput, false);
        } else {
            AppendEntryInternal("Quarantined scripts (" + std::to_string(gQuarantinedFiles.size()) + "):", LogSeverity::Warning, false);
            for (const auto& f : gQuarantinedFiles) {
                AppendEntryInternal("  - " + f, LogSeverity::Warning, false);
            }
        }
        return;
    }

    // Direct XPLM DataRef inspection shorthand: =sim/... or bare sim/... (works even when Lua is halted)
    bool explicitEval = (!cmd.empty() && cmd[0] == '=');
    if (explicitEval) {
        std::string rhs = Trim(cmd.substr(1));
        if (LooksLikeDataRefPath(rhs)) {
            if (TryInspectDataRef(rhs)) {
                return;
            }
            AppendEntryInternal("DataRef not found: " + rhs, LogSeverity::Error, false);
            return;
        }
    } else if (LooksLikeDataRefPath(cmd)) {
        if (TryInspectDataRef(cmd)) {
            return;
        }
    }

    lua_State* L = flywithlua::FWLLua;
    if (L == nullptr || !flywithlua::LuaIsRunning) {
        AppendEntryInternal(
            "Lua engine is currently HALTED. Click [Reload Scripts] or [Resume] first (or use =sim/... to inspect DataRefs).",
            LogSeverity::Error, false);
        return;
    }

    const int savedTop = lua_gettop(L);

    // Temporarily capture global print() into this console for the duration of this REPL call
    lua_getglobal(L, "print");
    const int savedPrintIdx = lua_gettop(L);
    lua_pushcfunction(L, ReplLuaPrintCapture);
    lua_setglobal(L, "print");

    // Suppress auto-open recursion during REPL execution
    gSuppressAutoOpen = true;

    // Compile: for `=expr`, always compile `return <expr>`. Otherwise try `return <cmd>`
    // first so bare expressions like `SCREEN_WIDTH` print their value, falling back to statement mode.
    int loadStatus = LUA_ERRSYNTAX;
    if (explicitEval) {
        std::string exprChunk = "return " + cmd.substr(1);
        loadStatus = luaL_loadbuffer(L, exprChunk.c_str(), exprChunk.size(), "=REPL");
    } else {
        std::string exprChunk = "return " + cmd;
        loadStatus = luaL_loadbuffer(L, exprChunk.c_str(), exprChunk.size(), "=REPL");
        if (loadStatus != 0) {
            lua_pop(L, 1); // pop expression syntax error
            loadStatus = luaL_loadbuffer(L, cmd.c_str(), cmd.size(), "=REPL");
        }
    }

    if (loadStatus != 0) {
        const char* err = lua_tostring(L, -1);
        const std::string errStr = flywithlua::ShortenPluginPathsInMessage(err ? err : "(unknown)");
        AppendMultilineInternal(std::string("REPL Syntax Error: ") + errStr,
                                LogSeverity::Error, false);
    } else {
        // Push traceback handler underneath compiled chunk
        lua_pushcfunction(L, ReplTracebackHandler);
        const int errHandlerIdx = lua_gettop(L) - 1;
        lua_insert(L, errHandlerIdx);

        const int callBase = lua_gettop(L); // index of chunk (results start here)
        const bool wasRunningBeforeRepl = flywithlua::LuaIsRunning;
        int callStatus = lua_pcall(L, 0, LUA_MULTRET, errHandlerIdx);
        // Protect the live Lua engine from legacy C++ bindings that directly set LuaIsRunning = false
        // on bad arguments instead of raising a Lua error.
        if (wasRunningBeforeRepl && !flywithlua::LuaIsRunning) {
            flywithlua::LuaIsRunning = true;
            AppendEntryInternal("(Protected prompt: Lua engine kept running.)", LogSeverity::ReplOutput, false);
        }
        if (callStatus != 0) {
            const char* err = lua_tostring(L, -1);
            const std::string errStr = flywithlua::ShortenPluginPathsInMessage(err ? err : "(unknown)");
            AppendMultilineInternal(std::string("REPL Error: ") + errStr,
                                    LogSeverity::Error, false);
        } else {
            int nResults = lua_gettop(L) - callBase + 1;
            if (nResults > 0) {
                std::ostringstream oss;
                oss << "=> ";
                for (int i = 0; i < nResults; ++i) {
                    if (i > 0) oss << ", ";
                    oss << FormatLuaValue(L, callBase + i, 0);
                }
                AppendMultilineInternal(oss.str(), LogSeverity::ReplOutput, false);
            }
        }
    }

    gSuppressAutoOpen = false;

    // Restore original global print() and exact Lua stack height
    lua_pushvalue(L, savedPrintIdx);
    lua_setglobal(L, "print");
    lua_settop(L, savedTop);
}

// ----------------------------------------------------------------------------
// Native C++ ImGui Developer Console Window
// ----------------------------------------------------------------------------

WindowGeometry MakeDefaultConsoleGeometry() {
    int scrL = 0, scrT = 0, scrR = 1920, scrB = 1080;
    ImgWindow::GetMainMonitorBoundsGlobal(&scrL, &scrT, &scrR, &scrB);
    int w = 900;
    int h = 520;
    int cx = (scrL + scrR) / 2;
    int left = cx - w / 2;
    int bottom = scrB + 80;
    int top = bottom + h;
    if (top > scrT - 60) {
        top = scrT - 60;
        bottom = top - h;
    }
    return WindowGeometry(left, top, left + w, bottom);
}

static std::string BuildRunScriptReplCommand(const std::string& chosenPath) {
    std::string displayPath = chosenPath;
    std::error_code ec;
    const std::filesystem::path canonChosen = std::filesystem::weakly_canonical(std::filesystem::path(chosenPath), ec);
    std::error_code ecMain;
    const std::filesystem::path canonMain = std::filesystem::weakly_canonical(std::filesystem::path(flywithlua::pluginMainDir), ecMain);
    if (!ec && !ecMain && !canonChosen.empty() && !canonMain.empty()) {
        std::error_code ecRel;
        const std::filesystem::path rel = std::filesystem::relative(canonChosen, canonMain, ecRel);
        if (!ecRel && !rel.empty()) {
            const std::string relStr = rel.generic_string();
            if (relStr.rfind("..", 0) != 0) {
                displayPath = relStr;
            }
        }
    }
    std::replace(displayPath.begin(), displayPath.end(), '\\', '/');
    std::string escaped;
    escaped.reserve(displayPath.size() + 4);
    for (char ch : displayPath) {
        if (ch == '"') escaped += "\\\"";
        else escaped.push_back(ch);
    }
    return "run_script(\"" + escaped + "\")";
}

class FWLDevConsoleWindow : public ImgWindow {
public:
    static constexpr int kMinConsoleWidth = 760;

    FWLDevConsoleWindow()
        : ImgWindow(
              flywithlua::LoadPersistedWindowGeometry("DevCon", MakeDefaultConsoleGeometry(), kMinConsoleWidth, 320),
              xplm_WindowDecorationSelfDecoratedResizable,
              xplm_WindowLayerFloatingWindows,
              flywithlua::imgui_mouse_cursors != 0) {
        SetWindowTitle("FlyWithLua -- Developer Console");
        flywithlua::DisableImGuiIniPersistence();
        SetWindowResizingLimits(kMinConsoleWidth, 320, 2400, 1600);
        SetUnscaledChrome(46, 187);
        // Only capture keyboard inside focused InputText boxes (lua>, Filter) or modal FileDialog --
        // never steal simulator hotkeys (like Quit X-Plane) merely on hover or popover open.
        SetCaptureKeyboardOnMouseFocus(false);
        auto loadBoolPref = [](const char* key, bool& dst) {
            std::string val = flywithlua::ChromeDetail::ReadPrefFromIni(key);
            if (!val.empty()) {
                dst = (std::atoi(val.c_str()) != 0);
            }
        };
        loadBoolPref("DevConWrap", mWrapLines);
        loadBoolPref("DevConAutoScroll", mAutoScroll);
        loadBoolPref("DevConShowErrors", mShowErrors);
        loadBoolPref("DevConShowWarnings", mShowWarnings);
        loadBoolPref("DevConShowInfo", mShowInfo);
        loadBoolPref("DevConShowRepl", mShowRepl);
        loadBoolPref("DevConMultiline", mMultilineRepl);
        loadBoolPref("DevConCopyTimestamps", mCopyTimestamps);
        std::snprintf(mSearchBuf, sizeof(mSearchBuf), "%s", gPersistedSearchBuf);
        LoadReplHistoryFromDisk(mHistory);
        SetVisible(true);
    }

    ~FWLDevConsoleWindow() override = default;

    void SyncVR() {
        moveForVR();
    }

    void ProcessPendingChrome() {
        if (flywithlua::ProcessPendingWindowChromeActions("DevCon", *this, mChromeState)) {
            SetWindowTitle("FlyWithLua -- Developer Console");
        }
    }

    void SavePrefsBeforeClose() {
        std::snprintf(gPersistedSearchBuf, sizeof(gPersistedSearchBuf), "%s", mSearchBuf);
        flywithlua::SaveWindowGeometryNow("DevCon", mChromeState, *this);
    }

    void FocusPromptOnNextFrame() {
        // Never auto-capture keyboard focus in VR (avoids popping up X-Plane's giant VR keyboard)
        if (!IsInVR()) {
            mRefocusRepl = true;
        }
    }

protected:
    ImGuiWindowFlags_ beforeBegin() override {
        if (!mThemeApplied) {
            ImGui::StyleColorsCharcoal();
            mThemeApplied = true;
        }
        return flywithlua::ApplyWindowChromeStyle(*this, mChromeState);
    }

    void buildInterface() override {
        const bool inVRTop = IsInVR();
        SetCaptureKeyboardOnMouseFocus(false);
        SetExplicitKeyboardFocus(!inVRTop && mRunFileDialogOpen);
        mVrWheelLatch.BeginFrame(inVRTop);

        ImFont* bodyFont = flywithlua::GetFontByName("Roboto-Regular-16");
        if (!bodyFont) bodyFont = flywithlua::GetFontByName("Roboto-Regular");
        if (!bodyFont) bodyFont = flywithlua::GetDefaultFont();

        ImFont* monoFont = flywithlua::GetFontByName("RobotoMono-Regular-13");
        if (!monoFont) monoFont = flywithlua::GetFontByName("RobotoMono-Regular-16");
        if (!monoFont) monoFont = flywithlua::GetFontByName("RobotoMono-Regular");
        if (!monoFont) monoFont = flywithlua::GetFontByName("ProggyForever");

        // Match 16px body chrome height so the lua> input box aligns pixel-for-pixel with lua> and [Run]/[Multi]/[Help]
        ImFont* replFont = flywithlua::GetFontByName("RobotoMono-Regular-16");
        if (!replFont) replFont = monoFont;

        if (bodyFont) {
            ImGui::PushFont(bodyFont);
        }

        ImFont* smallFont = flywithlua::GetFontByName("Roboto-Regular-13");
        ImFont* boldFont = flywithlua::GetFontByName("Roboto-Bold-16");
        if (!boldFont) boldFont = flywithlua::GetFontByName("Roboto-Bold");
        if (!boldFont) boldFont = ImGui::GetFont(ImGui::ImFontRole::Bold);
        ImFont* boldSmallFont = flywithlua::GetFontByName("Roboto-Bold-13");
        if (!boldSmallFont) boldSmallFont = boldFont;

        // Helper for crisp native 15px dropdown menu typography on ImGui v1.92+
        auto pushMenuFont = [](ImFont* f) {
            if (!f) return;
#if defined(IMGUI_VERSION_NUM) && (IMGUI_VERSION_NUM >= 19200)
            ImGui::PushFont(f, 15.0f);
#else
            ImGui::PushFont(f);
#endif
        };

        // Single-click UX fix: while the lua> prompt (or Filter box) has keyboard focus,
        // ImGui keeps ActiveId set until that InputText runs later in the frame -- forcing
        // users to click TWICE on any button above it ([X], Reload, Clear, Copy, Zoom, etc.).
        // If the user left-clicks outside the focused input rect, clear ActiveId up front so
        // buttons above and beside the prompt fire immediately on the first click.
        if (ImGui::IsMouseClicked(ImGuiMouseButton_Left)) {
            const ImGuiID activeId = ImGui::GetActiveID();
            const ImVec2 mp = ImGui::GetMousePos();
            auto outsideRect = [&](const ImVec2& rMin, const ImVec2& rMax) {
                return (rMax.x > rMin.x && rMax.y > rMin.y) &&
                       (mp.x < rMin.x || mp.x > rMax.x || mp.y < rMin.y || mp.y > rMax.y);
            };
            if (activeId != 0 &&
                ((activeId == mReplItemId && outsideRect(mLastReplRectMin, mLastReplRectMax)) ||
                 (activeId == mSearchItemId && outsideRect(mLastSearchRectMin, mLastSearchRectMax)))) {
                ImGui::ClearActiveID();
            }
        }

        // Keep unscaled chrome dimensions exact for ImgWindow::ScaleWindowGeometry (1-line vs 4-line prompt)
        SetUnscaledChrome(46, mMultilineRepl ? 217 : 161);

        flywithlua::FWLWindowChromeConfig chromeCfg;
        chromeCfg.idPrefix = "DevCon";
        chromeCfg.title = "FlyWithLua Developer Console";
        chromeCfg.subtitle = "Live diagnostic log, quarantine control & protected Lua prompt";
        chromeCfg.showPopOut = true;
        chromeCfg.showGlass = true;
        chromeCfg.showZoom = true;
        chromeCfg.scaleWindowOnZoom = true;
        chromeCfg.compactTitleInDragBar = true;
        chromeCfg.compactInlineStatus = true;

        if (!flywithlua::BeginWindowChromeBody(
                *this,
                mChromeState,
                chromeCfg,
                [boldSmallFont]() {
                    if (flywithlua::LuaIsRunning) {
                        gStoppedByUser = false;
                        if (boldSmallFont) ImGui::PushFont(boldSmallFont);
                        ImGui::Badge("LUA RUNNING", ImGui::ImGuiBadgeVariant_Success);
                        if (boldSmallFont) ImGui::PopFont();
                    } else if (gStoppedByUser) {
                        if (boldSmallFont) ImGui::PushFont(boldSmallFont);
                        ImGui::Badge("LUA PAUSED", ImGui::ImGuiBadgeVariant_Warning);
                        if (boldSmallFont) ImGui::PopFont();
                    } else {
                        ImGui::Badge("LUA HALTED", ImGui::ImGuiBadgeVariant_Danger);
                    }
                    ImGui::TimedTooltip::TextMD(
                        flywithlua::LuaIsRunning
                            ? "**Lua Engine Active:** Scripts are running normally."
                            : (gStoppedByUser
                                   ? "**Lua Engine Paused:** Paused by user via **Pause Lua**. Click **Resume Lua** to continue cleanly."
                                   : "**Lua Engine Halted:** Fix the error below, then click **Reload Scripts** to restart cleanly."));
                },
                []() {
                    bool autoOpen = (flywithlua::dev_console_auto_open_on_error != 0);
                    if (ImGui::ToggleButton("Auto-open on error##DevConAutoOpen", &autoOpen)) {
                        flywithlua::dev_console_auto_open_on_error = autoOpen ? 1 : 0;
                        flywithlua::scu::UpdatePrefInIniFile("DevConsoleAutoOpenOnError", autoOpen ? "1" : "0");
                    }
                    ImGui::TimedTooltip::TextMD(
                        "**Auto-Open Console on Lua Error**\n\n"
                        "Automatically pops open the Developer Console whenever a `FlyWithLua Error` occurs.\n\n"
                        "*Saved as `DevConsoleAutoOpenOnError` in `fwl_prefs.ini`.*");

                    ImGui::SameLine(0.0f, 8.0f);
                    ImGui::TextDisabled("|");
                    ImGui::SameLine(0.0f, 8.0f);
                    const bool macrosOpen = flywithlua::macrobrowser::IsWindowOpen();
                    if (macrosOpen) {
                        ImGui::PushStyleColor(ImGuiCol_Button, ImVec4(0.20f, 0.40f, 0.64f, 0.85f));
                        ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.26f, 0.50f, 0.78f, 0.95f));
                        ImGui::PushStyleColor(ImGuiCol_Border, ImVec4(0.46f, 0.72f, 1.0f, 0.85f));
                    }
                    if (ImGui::ButtonLink("Macros##DevConOpenMacros")) {
                        flywithlua::EnqueueFollowupCommand(flywithlua::MyToggleMacroBrowserCommand);
                    }
                    if (macrosOpen) {
                        ImGui::PopStyleColor(3);
                    }
                    ImGui::TimedTooltip::TextMD(
                        macrosOpen
                            ? "**FlyWithLua Macros**  <badge=success>OPEN</badge>\n\nClick to close the Macros Browser window."
                            : "**FlyWithLua Macros**  <pill bg=#555B66 fg=#F0F2F5>CLOSED</pill>\n\nClick to open the searchable Macros Browser window.");

                    ImGui::SameLine(0.0f, 6.0f);
                    if (ImGui::ButtonLink("Reference Manual##DevConRefManual")) {
                        gPendingAction = PendingAction::OpenReferenceManual;
                    }
                    ImGui::TimedTooltip::TextMD(
                        "**FlyWithLua Reference Manual**\n\n"
                        "Opens (or brings to front) the built-in searchable **FlyWithLua NG+ Reference Manual** right inside X-Plane.\n\n"
                        "*Also available via `Plugins > FlyWithLua > Reference Manual` or typing `:manual` in the prompt below.*");
                })) {
            flywithlua::EndWindowChromeBody();

        // Modal Lua Script File Picker (called unconditionally so ImGee's FileDialogState resets cleanly
        // when closed, guaranteeing each preset folder opens in its requested directory).
        if (ImGui::OpenFileDialog("Run Lua Script##DevConRunFile",
                                  &mRunFileDialogOpen,
                                  &mRunFileChosenPath,
                                  mRunFileStartDir.c_str(),
                                  ".lua;.fwl",
                                  "Run"))
        {
            if (!mRunFileChosenPath.empty()) {
                const std::string cmd = BuildRunScriptReplCommand(mRunFileChosenPath);
                if (mHistory.empty() || mHistory.back() != cmd) {
                    mHistory.push_back(cmd);
                    if (mHistory.size() > kMaxReplHistory) {
                        mHistory.erase(mHistory.begin());
                    }
                    SaveReplHistoryToDisk(mHistory);
                }
                mHistoryPos = -1;
                gPendingReplCommand = cmd;
            }
        }
            if (bodyFont) ImGui::PopFont();
            return;
        }

        // Snapshot counts & build filtered log entries
        size_t errCount = 0;
        size_t warnCount = 0;
        size_t replCount = 0;
        uint64_t gen = 0;
        std::vector<LogEntry> filtered;
        {
            std::lock_guard<std::mutex> lock(gLogMutex);
            errCount = gErrorCount;
            warnCount = gWarningCount;
            gen = gLogGeneration;
            filtered.reserve(gEntries.size());
            for (const auto& e : gEntries) {
                const bool isRepl = (e.severity == LogSeverity::ReplInput || e.severity == LogSeverity::ReplOutput);
                if (isRepl) ++replCount;
                if (e.severity == LogSeverity::Error && !mShowErrors) continue;
                if (e.severity == LogSeverity::Warning && !mShowWarnings) continue;
                if (e.severity == LogSeverity::Info && !mShowInfo) continue;
                if (isRepl && !mShowRepl) continue;
                if (mSearchBuf[0] != '\0' && !ContainsCaseInsensitive(EntryPlainText(e), mSearchBuf)) continue;
                filtered.push_back(e);
            }
        }
        const bool logChanged = (gen != mLastSeenGen);
        mLastSeenGen = gen;

        // --------------------------------------------------------------------
        // TOOLBAR ROW 1: Engine/Quarantine actions (left) + Filter box (right-aligned)
        // --------------------------------------------------------------------
        if (ImGui::ButtonLink("Reload Scripts")) {
            flywithlua::EnqueueFollowupCommand(flywithlua::MyReloadScriptsCommand);
        }
        ImGui::TimedTooltip::TextMD("**Reload All Lua Scripts**\n\nRestarts the Lua VM and reloads every script in `Scripts/`. Safe to click even when Lua is halted.");

        ImGui::SameLine();
        if (flywithlua::LuaIsRunning) {
            if (ImGui::ButtonLink("Pause Lua")) {
                gPendingAction = PendingAction::StopLua;
            }
            ImGui::TimedTooltip::TextMD("**Pause Lua Engine**\n\nPauses Lua script execution without unloading FlyWithLua. Click **Resume Lua** afterward to continue right where you left off.");
        } else {
            if (ImGui::ButtonLink(gStoppedByUser ? "Resume Lua" : "Resume")) {
                gPendingAction = PendingAction::ResumeLua;
            }
            ImGui::TimedTooltip::TextMD(
                gStoppedByUser
                    ? "**Resume Lua Engine**\n\nResumes running your loaded Lua scripts right where they were paused."
                    : "**Try to Resume Lua Engine**\n\nClears the Lua stack and sets `LuaIsRunning = true` without reloading scripts.");
        }

        ImGui::SameLine();
        if (ImGui::ButtonLink("Debug File")) {
            gPendingAction = PendingAction::WriteDebugFile;
        }
        ImGui::TimedTooltip::TextMD("**Write Debug File**\n\nWrites `FlyWithLua_Debug.txt` in your X-Plane root folder.");

        ImGui::SameLine();
        ImGui::TextDisabled("|");
        ImGui::SameLine();

        const ImVec2 hostWinPos = ImGui::GetWindowPos();
        const ImVec2 hostWinSize = ImGui::GetWindowSize();

        // Independent single-item ImGee MenuStrips for Quarantine, Run File, and Scripts:
        // keeps 100% of ImGee's built-in BeginStripMenu perks (global ICON_FA_CARET_DOWN/UP,
        // flip-on-open, auto-flush -1px border overlap, opaque backdrop over Glass, toggle-close,
        // and MenuItemLink wheel-nav) WITHOUT accidental hover-switching across neighbor buttons!
        ImGui::MenuStripConfig stripCfg;
        stripCfg.anchor            = ImGuiPopupAnchor_BelowItem;
        stripCfg.align             = ImGuiPopupAlign_Auto;
        stripCfg.autoSameLine      = false;
        stripCfg.showCaret         = true;
        stripCfg.flipCaretOnOpen   = true;
        stripCfg.matchTriggerWidth = false;
        stripCfg.dynamicCursors    = true;
        stripCfg.opaquePopup       = true;

        ImVec2 row1LastBtnMin(0.0f, 0.0f);
        ImVec2 row1LastBtnMax(0.0f, 0.0f);

        // 1. Unified Quarantine menu (toggle Developer Mode / return quarantined scripts)
        if (ImGui::BeginMenuStrip("##DevConQtStrip", &stripCfg, &mQtStripState)) {
            const bool noQuarantine = (flywithlua::developer_mode != 0);
            const size_t qtCount = gQuarantinedFiles.size();
            char qtBtnLabel[64];
            if (qtCount > 0) {
                std::snprintf(qtBtnLabel, sizeof(qtBtnLabel), "Quarantine (%zu)###QtMenuBtn", qtCount);
            } else if (noQuarantine) {
                std::snprintf(qtBtnLabel, sizeof(qtBtnLabel), "Quarantine: Off###QtMenuBtn");
            } else {
                std::snprintf(qtBtnLabel, sizeof(qtBtnLabel), "Quarantine: On###QtMenuBtn");
            }

            std::ostringstream qtTip;
            qtTip << "**Script Quarantine Control**  "
                  << (noQuarantine ? "<badge=warning>OFF (Dev Mode)</badge>"
                                   : "<pill bg=#555B66 fg=#F0F2F5>ON (Auto)</pill>")
                  << "\n\nClick to toggle auto-quarantine (`DeveloperMode`) or return quarantined `.lua` files back to `Scripts/`.";
            if (qtCount > 0) {
                qtTip << "\n\n**Currently quarantined (" << qtCount << "):**";
                const size_t showN = std::min(qtCount, static_cast<size_t>(8));
                for (size_t i = 0; i < showN; ++i) {
                    qtTip << "\n* `" << gQuarantinedFiles[i] << "`";
                }
                if (qtCount > showN) {
                    qtTip << "\n* *...and " << (qtCount - showN) << " more*";
                }
            } else {
                qtTip << "\n\n*(No scripts currently in Quarantine.)*";
            }
            const std::string qtTipStr = qtTip.str();

            int qtPushedCols = 0;
            if (qtCount > 0) {
                ImGui::PushStyleColor(ImGuiCol_Button, ImVec4(0.65f, 0.42f, 0.08f, 1.0f));
                ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.78f, 0.52f, 0.12f, 1.0f));
                ImGui::PushStyleColor(ImGuiCol_ButtonActive, ImVec4(0.84f, 0.57f, 0.16f, 1.0f));
                qtPushedCols = 3;
            } else if (noQuarantine) {
                // Soft caution amber: safety guard bypassed in Developer Mode (visible without shouting)
                ImGui::PushStyleColor(ImGuiCol_Button, ImVec4(0.46f, 0.36f, 0.10f, 0.52f));
                ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.56f, 0.44f, 0.13f, 0.70f));
                ImGui::PushStyleColor(ImGuiCol_ButtonActive, ImVec4(0.62f, 0.49f, 0.16f, 0.82f));
                qtPushedCols = 3;
            }

            const bool qtOpen = ImGui::BeginStripMenu(qtBtnLabel, qtTipStr.c_str());
            if (qtPushedCols > 0) {
                ImGui::PopStyleColor(qtPushedCols);
            }
            if (qtOpen) {
                if (bodyFont) pushMenuFont(bodyFont);
                bool devNoQt = (flywithlua::developer_mode != 0);
                if (ImGui::ToggleButton("Disable auto-quarantine (Developer Mode)##QtDevMode", &devNoQt)) {
                    flywithlua::developer_mode = devNoQt ? 1 : 0;
                    SyncDeveloperModeMenu();
                    bool saved = flywithlua::scu::UpdatePrefInIniFile("DeveloperMode", devNoQt ? "1" : "0");
                    AppendEntryInternal(
                        std::string("Developer Mode (Auto-Quarantine OFF) ") +
                            (devNoQt ? "ENABLED" : "DISABLED") +
                            (saved ? " -- saved to fwl_prefs.ini." : " -- active for this session."),
                        LogSeverity::Info, false);
                }
                if (devNoQt) {
                    ImGui::TimedTooltip::TextMD(
                        "**Auto-Quarantine is Currently OFF**  <badge=warning>DEV MODE</badge>\n\n"
                        "Broken scripts stay in `Scripts/` so you can edit and hit **Reload Scripts** immediately, and reload TTS notices are silenced.\n\n"
                        "Click to turn normal auto-quarantine protection back **ON**.");
                } else {
                    ImGui::TimedTooltip::TextMD(
                        "**Auto-Quarantine is Currently ON**  <pill bg=#555B66 fg=#F0F2F5>NORMAL</pill>\n\n"
                        "Crashing scripts are automatically moved to `Scripts (Quarantine)/` so remaining scripts keep running.\n\n"
                        "Click to turn auto-quarantine **OFF** (Developer Mode) while developing or debugging scripts.");
                }
                ImGui::TextDisabled("Leaves broken scripts in Scripts/ so you can edit & reload immediately.");
                ImGui::TextDisabled("Changes take effect and are saved immediately to fwl_prefs.ini.");
                ImGui::Separator();

                if (qtCount == 0) {
                    ImGui::TextDisabled("No scripts currently in Quarantine.");
                } else {
                    ImGui::TextDisabled("Quarantined (%zu):", qtCount);
                    const size_t showN = std::min(qtCount, static_cast<size_t>(10));
                    const ImVec4 badgeFg(1.0f, 1.0f, 1.0f, 1.0f);
                    const ImVec4 scriptBadgeBg(0.145f, 0.388f, 0.922f, 1.0f); // #2563EB [S]
                    const ImVec4 addonBadgeBg(0.427f, 0.157f, 0.851f, 1.0f);  // #6D28D9 [A]
                    for (size_t i = 0; i < showN; ++i) {
                        const std::string& rel = gQuarantinedFiles[i];
                        const size_t slashPos = rel.find('/');
                        const bool isAddon = (slashPos != std::string::npos);
                        ImGui::AlignTextToFramePadding();
                        if (boldFont) pushMenuFont(boldFont);
                        ImGui::Badge(isAddon ? "A" : "S", isAddon ? addonBadgeBg : scriptBadgeBg, &badgeFg);
                        if (boldFont) ImGui::PopFont();
                        ImGui::SameLine(0.0f, 6.0f);
                        if (isAddon) {
                            const std::string folderName = rel.substr(0, slashPos);
                            ImGui::TextUnformatted(folderName.c_str());
                            ImGui::SameLine(0.0f, 6.0f);
                            ImGui::TextDisabled("(add-on)");
                        } else {
                            ImGui::TextUnformatted(rel.c_str());
                        }
                    }
                    if (qtCount > showN) {
                        ImGui::TextDisabled("...and %zu more", qtCount - showN);
                    }

                    ImGui::Spacing();
                    ImGui::Separator();
                    ImGui::Spacing();

                    char retLbl[96];
                    std::snprintf(retLbl, sizeof(retLbl), "Return All Quarantined Scripts (%zu) & Reload", qtCount);
                    if (boldFont) pushMenuFont(boldFont);
                    const float retBtnW = ImGui::CalcTextSize(retLbl).x + ImGui::GetStyle().FramePadding.x * 2.0f;
                    const float availW = ImGui::GetContentRegionAvail().x;
                    if (availW > retBtnW) {
                        ImGui::SetCursorPosX(ImGui::GetCursorPosX() + (availW - retBtnW));
                    }
                    ImGui::PushStyleColor(ImGuiCol_Button,        ImVec4(0.14f, 0.52f, 0.28f, 1.0f));
                    ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.18f, 0.62f, 0.34f, 1.0f));
                    ImGui::PushStyleColor(ImGuiCol_ButtonActive,  ImVec4(0.11f, 0.44f, 0.23f, 1.0f));
                    ImGui::PushStyleColor(ImGuiCol_Text,          ImVec4(1.00f, 1.00f, 1.00f, 1.0f));
                    if (ImGui::ButtonLink(retLbl)) {
                        gPendingAction = PendingAction::ReturnQuarantined;
                        ImGui::CloseCurrentPopup();
                    }
                    ImGui::PopStyleColor(4);
                    if (boldFont) ImGui::PopFont();
                    ImGui::TimedTooltip::TextMD(
                        "**Return All Quarantined Scripts & Reload**\n\n"
                        "Moves all quarantined scripts and add-on folders from `Scripts (Quarantine)/` back into `Scripts/` and immediately reloads Lua.");
                }

                if (bodyFont) ImGui::PopFont();
                ImGui::EndStripMenu();
            }
            ImGui::EndMenuStrip();
        }

        // 2. Run File... menu (ImGee MenuItemLink entries with native wheel-nav & Lens tooltips)
        ImGui::SameLine();
        if (ImGui::BeginMenuStrip("##DevConRfStrip", &stripCfg, &mRfStripState)) {
            static const char* kRunFileTip =
                "**Run a Lua Script File**\n\n"
                "Browse and run any `.lua` or `.fwl` script directly inside the running Lua VM.\n\n"
                "If the script is lazy (registers a macro) or already loaded, **Run File** automatically opens or brings its window to front!";

            if (ImGui::BeginStripMenu("Run File###RunFileMenuBtn", kRunFileTip)) {
                if (bodyFont) pushMenuFont(bodyFont);
                ImGui::TextDisabled("Open Lua Script Browser In:");
                ImGui::Separator();

                auto openBrowserIn = [&](const std::filesystem::path& dirPath) {
                    std::error_code ec;
                    if (std::filesystem::exists(dirPath, ec) && std::filesystem::is_directory(dirPath, ec)) {
                        mRunFileStartDir = dirPath.string();
                    } else if (!flywithlua::pluginMainDir.empty()) {
                        mRunFileStartDir = std::filesystem::path(flywithlua::pluginMainDir).string();
                    } else {
                        mRunFileStartDir = ".";
                    }
                    mRunFileDialogOpen = true;
                    ImGui::CloseCurrentPopup();
                };

                const std::filesystem::path mainDir(flywithlua::pluginMainDir);
                const std::filesystem::path scriptsDir  = mainDir / "Scripts";
                const std::filesystem::path disabledDir = mainDir / "Scripts (disabled)";
                const std::filesystem::path legacyDir   = disabledDir / "Legacy_OpenGL";

                if (ImGui::MenuItemLink("Scripts (disabled)/ ...##RunFileDisabled")) {
                    openBrowserIn(disabledDir);
                }
                ImGui::TimedTooltip::TextMD("Browse demo scripts in `Scripts (disabled)/` and run one safely via `run_script()`.");

                if (ImGui::MenuItemLink("Scripts/ ...##RunFileActive")) {
                    openBrowserIn(scriptsDir);
                }
                ImGui::TimedTooltip::TextMD("Browse active scripts in `Scripts/` (opens or focuses already-loaded scripts without re-running).");

                int xpVer = 0, sdkVer = 0;
                XPLMHostApplicationID hostId = xplm_Host_Unknown;
                XPLMGetVersions(&xpVer, &sdkVer, &hostId);
                std::error_code ec;
                if (xpVer < 12000 && std::filesystem::exists(legacyDir, ec) && std::filesystem::is_directory(legacyDir, ec)) {
                    if (ImGui::MenuItemLink("Scripts (disabled)/Legacy_OpenGL/ ...##RunFileLegacy")) {
                        openBrowserIn(legacyDir);
                    }
                    ImGui::TimedTooltip::TextMD("Browse archived legacy OpenGL & plain floating-window demos.");
                }

                ImGui::Separator();
                if (ImGui::MenuItemLink("FlyWithLua Folder/ ...##RunFileRoot")) {
                    openBrowserIn(mainDir);
                }
                ImGui::TimedTooltip::TextMD("Browse from the top-level `Resources/plugins/FlyWithLua/` directory.");

                char sysPathBuf[1024] = {0};
                XPLMGetSystemPath(sysPathBuf);
                std::string sysPathStr(sysPathBuf);
                while (sysPathStr.size() > 1 && (sysPathStr.back() == '/' || sysPathStr.back() == '\\')) {
                    if (sysPathStr.size() == 3 && sysPathStr[1] == ':') break;
                    sysPathStr.pop_back();
                }
                if (!sysPathStr.empty()) {
                    const std::filesystem::path xpRootDir(sysPathStr);
                    if (ImGui::MenuItemLink("X-Plane Folder/ ...##RunFileXPRoot")) {
                        openBrowserIn(xpRootDir);
                    }
                    ImGui::TimedTooltip::TextMD("Browse from the top-level X-Plane root folder (e.g. to reach Aircraft or other folders).");
                }

                if (bodyFont) ImGui::PopFont();
                ImGui::EndStripMenu();
            }
            ImGui::EndMenuStrip();
        }

        // 3. Loaded Scripts menu (fixed width, full 16px body font, pinned header/footer, collapsible zippies)
        ImGui::SameLine();
        ImGui::MenuStripConfig scStripCfg = stripCfg;
        scStripCfg.popupFlags |= ImGuiWindowFlags_NoScrollbar | ImGuiWindowFlags_NoScrollWithMouse;
        if (ImGui::BeginMenuStrip("##DevConScStrip", &scStripCfg, &mScStripState)) {
            {
                const auto loadedAll = flywithlua::GetLoadedScriptSummaries();
                const auto skippedList = flywithlua::GetSessionSkippedScripts();

                std::vector<const flywithlua::LoadedScriptSummary*> addonsSec, scriptsSec, manualSec, internalsSec;
                size_t openWindowScriptCount = 0;
                size_t runOnceDisabledCount = 0;
                for (const auto& s : loadedAll) {
                    switch (s.origin) {
                        case flywithlua::ScriptOrigin::SubfolderAddon: addonsSec.push_back(&s); break;
                        case flywithlua::ScriptOrigin::UserScript:     scriptsSec.push_back(&s); break;
                        case flywithlua::ScriptOrigin::ManualRun:      manualSec.push_back(&s); break;
                        case flywithlua::ScriptOrigin::Internal:       internalsSec.push_back(&s); break;
                    }
                    if (s.origin != flywithlua::ScriptOrigin::Internal && s.visibleWindowCount > 0) {
                        ++openWindowScriptCount;
                    }
                    if (s.runningOnce) {
                        ++runOnceDisabledCount;
                    }
                }
                const size_t userScriptCount = addonsSec.size() + scriptsSec.size() + manualSec.size();
                const size_t skippedCount = skippedList.size();
                const size_t normalActiveCount = (userScriptCount >= runOnceDisabledCount) ? (userScriptCount - runOnceDisabledCount) : 0;

                char scBtnLabel[64];
                if (skippedCount > 0 && runOnceDisabledCount > 0) {
                    std::snprintf(scBtnLabel, sizeof(scBtnLabel), "Scripts (%zu+%zu/-%zu)###ScriptsMenuBtn",
                                  normalActiveCount, runOnceDisabledCount, skippedCount);
                } else if (skippedCount > 0) {
                    std::snprintf(scBtnLabel, sizeof(scBtnLabel), "Scripts (%zu/-%zu)###ScriptsMenuBtn",
                                  userScriptCount, skippedCount);
                } else if (runOnceDisabledCount > 0) {
                    std::snprintf(scBtnLabel, sizeof(scBtnLabel), "Scripts (%zu+%zu)###ScriptsMenuBtn",
                                  normalActiveCount, runOnceDisabledCount);
                } else {
                    std::snprintf(scBtnLabel, sizeof(scBtnLabel), "Scripts (%zu)###ScriptsMenuBtn",
                                  userScriptCount);
                }

                std::ostringstream scTip;
                scTip << "**Loaded Lua Scripts**  <pill bg=#2563eb fg=#F0F2F5>" << userScriptCount << " active</pill>";
                if (openWindowScriptCount > 0) {
                    scTip << "  <badge=success>" << openWindowScriptCount << " window" << (openWindowScriptCount == 1 ? "" : "s") << " open</badge>";
                }
                if (runOnceDisabledCount > 0) {
                    scTip << "  <badge=warning>" << runOnceDisabledCount << " run once</badge>";
                }
                if (skippedCount > 0) {
                    scTip << "  <badge=warning>" << skippedCount << " skipped</badge>";
                }
                scTip << "\n\nClick to inspect loaded scripts, **Open / Focus / Close** their windows, **Run** script commands, or check/uncheck scripts to batch **Apply & Reload** (or **Run Once** on skipped scripts).";
                const std::string scTipStr = scTip.str();

                // Build concise single-line subtitle for each script (macro name or command description)
                auto getInlineSubtitle = [](const flywithlua::LoadedScriptSummary& s) -> std::string {
                    if (s.macros.size() == 1) {
                        return s.macros[0];
                    }
                    if (s.macros.size() > 1) {
                        return s.macros[0] + " (+" + std::to_string(s.macros.size() - 1) + ")";
                    }
                    if (s.commandInfos.size() == 1) {
                        return !s.commandInfos[0].description.empty()
                                   ? s.commandInfos[0].description
                                   : s.commandInfos[0].name;
                    }
                    if (s.commandInfos.size() > 1) {
                        return std::to_string(s.commandInfos.size()) + " commands";
                    }
                    if (s.commands.size() == 1) {
                        return s.commands[0];
                    }
                    if (s.commands.size() > 1) {
                        return std::to_string(s.commands.size()) + " commands";
                    }
                    return {};
                };

                auto ellipsizeToWidth = [](const std::string& text, float maxW) -> std::string {
                    if (text.empty() || maxW <= 12.0f) return {};
                    if (ImGui::CalcTextSize(text.c_str()).x <= maxW) return text;
                    static const char* kEllipsis = "...";
                    const float ellW = ImGui::CalcTextSize(kEllipsis).x;
                    if (ellW >= maxW) return kEllipsis;
                    const float budget = maxW - ellW;
                    size_t cut = text.size();
                    while (cut > 0) {
                        --cut;
                        while (cut > 0 && (static_cast<unsigned char>(text[cut]) & 0xC0) == 0x80) {
                            --cut;
                        }
                        if (ImGui::CalcTextSize(text.c_str(), text.c_str() + cut).x <= budget) {
                            break;
                        }
                    }
                    while (cut > 0 && text[cut - 1] == ' ') --cut;
                    return text.substr(0, cut) + kEllipsis;
                };

                // Fixed popup width (never resizes or shifts horizontally when toggling zippies)
                // and dynamic max height stopping cleanly above the bottom lua> bar; ImGee's
                // native SlideToFit (ImGuiPopupAlign_Auto + clampToViewport) keeps it left-anchored
                // under Scripts (N) and slides left only by the actual right-edge overflow!
                const float hostLeft   = hostWinPos.x + 8.0f;
                const float hostRight  = hostWinPos.x + hostWinSize.x - 8.0f;
                const float estBtnBotY = (!mScStripState._slots_prev.empty())
                                             ? mScStripState._slots_prev.back().rect_max.y
                                             : (ImGui::GetCursorScreenPos().y + ImGui::GetFrameHeight());
                const float estPopY    = estBtnBotY - 1.0f;
                float hostBottom       = hostWinPos.y + hostWinSize.y - 8.0f;
                if (mShowRepl && mLastReplRectMin.y > estPopY + 120.0f) {
                    hostBottom = std::min(hostBottom, mLastReplRectMin.y - 10.0f);
                }
                const float availTotalH = std::max(140.0f, hostBottom - estPopY);
                const float maxAllowedW = std::max(320.0f, hostRight - hostLeft);

                constexpr float kFixedScriptsPopW = 592.0f;
                const float popW = std::min(maxAllowedW, kFixedScriptsPopW);

                int scPushedCols = 0;
                if (skippedCount > 0 || runOnceDisabledCount > 0) {
                    ImGui::PushStyleColor(ImGuiCol_Button, ImVec4(0.46f, 0.36f, 0.10f, 0.58f));
                    ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.58f, 0.45f, 0.13f, 0.78f));
                    ImGui::PushStyleColor(ImGuiCol_ButtonActive, ImVec4(0.64f, 0.50f, 0.16f, 0.86f));
                    scPushedCols = 3;
                }

                // Pass nullptr for tooltip_md here so SetNextWindowSizeConstraints(popW) is consumed
                // ONLY by the Scripts popup and NEVER leaks into the closed button's TimedTooltip window!
                ImGui::SetNextWindowSizeConstraints(ImVec2(popW, 0.0f), ImVec2(popW, availTotalH));
                ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(10.0f, 8.0f));
                const bool scOpen = ImGui::BeginStripMenu(scBtnLabel, nullptr);
                ImGui::PopStyleVar();
                if (scPushedCols > 0) {
                    ImGui::PopStyleColor(scPushedCols);
                }

                if (scOpen) {
                    gReopenScriptsPopoverNextFrame = false;
                    if (bodyFont) pushMenuFont(bodyFont);
                    if (ImGui::IsWindowAppearing()) {
                        mPendingSkipKeys.clear();
                        mPendingEnableKeys.clear();
                        mPendingPersistSkipKeys.clear();
                        mPendingScrollToSection.clear();
                        mPendingScrollFrames = 0;
                        mLastScriptsBodyH = 0.0f;
                    }

                    // Pinned bold header (15px bold; stays fixed above the scrolling section list)
                    if (boldFont) pushMenuFont(boldFont);
                    ImGui::TextUnformatted("Loaded Scripts");
                    if (boldFont) ImGui::PopFont();
                    ImGui::SameLine();
                    if (skippedCount > 0 && runOnceDisabledCount > 0) {
                        ImGui::TextDisabled("(%zu active, %zu run once, %zu skipped)", normalActiveCount, runOnceDisabledCount, skippedCount);
                    } else if (skippedCount > 0) {
                        ImGui::TextDisabled("(%zu active, %zu skipped)", userScriptCount, skippedCount);
                    } else if (runOnceDisabledCount > 0) {
                        ImGui::TextDisabled("(%zu active, %zu run once)", normalActiveCount, runOnceDisabledCount);
                    } else {
                        ImGui::TextDisabled("(%zu active)", userScriptCount);
                    }
                    ImGui::Separator();

                    const bool hasPendingBatch = (!mPendingSkipKeys.empty() || !mPendingEnableKeys.empty());
                    const float headerUsedH    = ImGui::GetCursorPosY();
                    const float footerReserveH = hasPendingBatch
                        ? (ImGui::GetFrameHeight() + ImGui::GetTextLineHeightWithSpacing() + 20.0f)
                        : 0.0f;
                    const float bodyMaxH       = std::max(80.0f, availTotalH - headerUsedH - footerReserveH - 12.0f);
                    float estInitH = 0.0f;
                    if (mLastScriptsBodyH <= 1.0f) {
                        const float rowH = ImGui::GetFrameHeight() + 6.0f;
                        const float secH = ImGui::GetTextLineHeight() + 18.0f;
                        auto addEst = [&](size_t n, bool open) {
                            if (n == 0) return;
                            estInitH += secH + (open ? (static_cast<float>(n) * rowH + 6.0f) : 0.0f);
                        };
                        addEst(addonsSec.size(), mSecAddonsOpen);
                        addEst(scriptsSec.size(), mSecScriptsOpen);
                        addEst(manualSec.size(), mSecManualOpen);
                        addEst(skippedList.size(), mSecSkippedOpen);
                        addEst(internalsSec.size(), mSecInternalsOpen);
                        estInitH = std::max(60.0f, estInitH + 8.0f);
                    }
                    const float bodyH = std::min(bodyMaxH, (mLastScriptsBodyH > 1.0f) ? mLastScriptsBodyH : estInitH);
                    const bool scHasScrollbar = ((mLastScriptsBodyH > 1.0f) ? mLastScriptsBodyH : estInitH) > (bodyMaxH + 0.5f);
                    const float actRightBerth = scHasScrollbar ? 14.0f : 4.0f;
                    bool hasTwoActRow = (openWindowScriptCount > 0);
                    if (!hasTwoActRow) {
                        for (const auto& s : loadedAll) {
                            if (s.origin == flywithlua::ScriptOrigin::Internal) continue;
                            const size_t cc = !s.commandInfos.empty() ? s.commandInfos.size() : s.commands.size();
                            const bool hasPrimary = (s.totalWindowCount > 0 || s.openActionMacroIndex >= 0);
                            if (cc > 1 && hasPrimary) {
                                hasTwoActRow = true;
                                break;
                            }
                        }
                    }
                    const float actionsColW   = ((hasTwoActRow || !mPendingSkipKeys.empty()) ? 124.0f : 68.0f) + actRightBerth;
                    const float innerTableW   = std::max(180.0f, popW - (scHasScrollbar ? 38.0f : 22.0f) - actionsColW - 16.0f);
                    const float nameColW      = std::max(130.0f, innerTableW * 0.54f);
                    const bool showDescCol    = (innerTableW - nameColW >= 80.0f);

                    // Experimental tooltip presets for Loaded Scripts rows (hermetically sealed via TooltipConfig):
                    // - Active scripts & Internals: Cool Ice-Blue "Info Note"
                    // - Unchecked (pending-skip) & skipped scripts: Dark Slate "IDE Inspector Card"
                    ImGui::TimedTooltip::TooltipConfig infoNoteTipCfg = ImGui::TimedTooltip::GetConfig();
                    infoNoteTipCfg.bg_color              = ImVec4(0.910f, 0.949f, 0.992f, 1.0f); // #E8F2FD pastel sky paper
                    infoNoteTipCfg.border_color          = ImVec4(0.420f, 0.608f, 0.824f, 1.0f); // #6B9BD2 steel-blue border
                    infoNoteTipCfg.text_color            = ImVec4(0.059f, 0.090f, 0.165f, 1.0f); // #0F172A deep ink
                    infoNoteTipCfg.font_scale_multiplier = 0.92f;

                    ImGui::TimedTooltip::TooltipConfig darkCardTipCfg = ImGui::TimedTooltip::GetConfig();
                    darkCardTipCfg.bg_color              = ImVec4(0.106f, 0.141f, 0.196f, 1.0f); // #1B2432 deep charcoal-navy
                    darkCardTipCfg.border_color          = ImVec4(0.290f, 0.416f, 0.580f, 1.0f); // #4A6A94 slate-blue border
                    darkCardTipCfg.text_color            = ImVec4(0.910f, 0.933f, 0.965f, 1.0f); // #E8EEF6 crisp off-white
                    darkCardTipCfg.font_scale_multiplier = 0.92f;

                    ImGui::TimedTooltip::TooltipConfig infoNoteWideTipCfg = infoNoteTipCfg;
                    infoNoteWideTipCfg.default_wrap_width = 560.0f;
                    infoNoteWideTipCfg.max_wrap_width     = 640.0f;

                    ImGui::TimedTooltip::TooltipConfig darkCardWideTipCfg = darkCardTipCfg;
                    darkCardWideTipCfg.default_wrap_width = 560.0f;
                    darkCardWideTipCfg.max_wrap_width     = 640.0f;

                    auto scriptHasCmdTable = [](const flywithlua::LoadedScriptSummary& s) -> bool {
                        for (const auto& c : s.commandInfos) {
                            if (!c.description.empty()) return true;
                        }
                        return false;
                    };
                    auto pickRowTipCfg = [&](const flywithlua::LoadedScriptSummary& s, bool isEnabled) -> const ImGui::TimedTooltip::TooltipConfig* {
                        const bool wide = scriptHasCmdTable(s);
                        if (isEnabled) return wide ? &infoNoteWideTipCfg : &infoNoteTipCfg;
                        return wide ? &darkCardWideTipCfg : &darkCardTipCfg;
                    };

                    // Helper to format the body Markdown (below the filleted index-card title tab + path row)
                    auto buildScriptTooltipBody = [](const flywithlua::LoadedScriptSummary& s, bool allowSkipHint, bool isEnabled) -> std::string {
                        auto escapeMd = [](const std::string& raw, bool escapePipe) -> std::string {
                            std::string out;
                            out.reserve(raw.size());
                            for (char ch : raw) {
                                if (ch == '<') out += "&lt;";
                                else if (ch == '>') out += "&gt;";
                                else if (ch == '\r' || ch == '\n') out.push_back(' ');
                                else if (escapePipe && ch == '|') out += "\\|";
                                else out.push_back(ch);
                            }
                            return out;
                        };
                        std::ostringstream st;
                        bool hasPrior = false;
                        auto addGap = [&]() {
                            if (hasPrior) st << "\n\n";
                            hasPrior = true;
                        };
                        const char* macroPillBg  = isEnabled ? "#0F6B5B" : "#0D7A6D";
                        const char* cmdDescColor = isEnabled ? "#881337" : "#FDA4AF";

                        if (!s.stubTargetPath.empty()) {
                            addGap();
                            st << "**Launches:** `" << escapeMd(flywithlua::ShortenPluginPathsInMessage(s.stubTargetPath), false) << "`";
                        }
                        if (s.runningOnce) {
                            addGap();
                            st << (s.persistentDisabled
                                       ? "<color=#FBBF24><b>Running once (this session only)</b></color> *(marked disabled in settings -- will return to Skipped / Disabled on next reload or restart)*."
                                       : "<color=#FBBF24><b>Running once (this session only)</b></color> *(will return to Skipped / Disabled on next reload)*.");
                        }

                        if (s.macros.size() == 1) {
                            addGap();
                            st << "**Macro:** <big><b><pill bg=" << macroPillBg << " fg=#FFFFFF>"
                               << escapeMd(s.macros[0], false) << "</pill></b></big>";
                        } else if (s.macros.size() > 1) {
                            addGap();
                            st << "**Macros:**";
                            for (const auto& m : s.macros) {
                                st << " <big><b><pill bg=" << macroPillBg << " fg=#FFFFFF>"
                                   << escapeMd(m, false) << "</pill></b></big>";
                            }
                        }

                        if (!s.commandInfos.empty()) {
                            bool hasAnyDesc = false;
                            for (const auto& c : s.commandInfos) {
                                if (!c.description.empty()) {
                                    hasAnyDesc = true;
                                    break;
                                }
                            }
                            const size_t showN = std::min<size_t>(s.commandInfos.size(), 12);
                            if (hasAnyDesc) {
                                addGap();
                                st << "| Command | Description |\n| :--- | :--- |";
                                for (size_t ci = 0; ci < showN; ++ci) {
                                    const auto& c = s.commandInfos[ci];
                                    st << "\n| <big><badge bg=#273952 fg=#E6F1FF mono>" << escapeMd(c.name, true) << "</badge></big> | ";
                                    if (!c.description.empty()) {
                                        st << "<color=" << cmdDescColor << "><b>" << escapeMd(c.description, true) << "</b></color>";
                                    }
                                    st << " |";
                                }
                                if (s.commandInfos.size() > showN) {
                                    st << "\n\n*...and " << (s.commandInfos.size() - showN) << " more*";
                                }
                            } else {
                                addGap();
                                st << "**Commands:**";
                                for (size_t ci = 0; ci < showN; ++ci) {
                                    st << "\n* <big><badge bg=#273952 fg=#E6F1FF mono>" << escapeMd(s.commandInfos[ci].name, false) << "</badge></big>";
                                }
                                if (s.commandInfos.size() > showN) {
                                    st << "\n* *...and " << (s.commandInfos.size() - showN) << " more*";
                                }
                            }
                        } else if (!s.commands.empty()) {
                            addGap();
                            st << "**Commands:**";
                            const size_t showN = std::min<size_t>(s.commands.size(), 12);
                            for (size_t ci = 0; ci < showN; ++ci) {
                                st << "\n* <big><badge bg=#273952 fg=#E6F1FF mono>" << escapeMd(s.commands[ci], false) << "</badge></big>";
                            }
                            if (s.commands.size() > showN) {
                                st << "\n* *...and " << (s.commands.size() - showN) << " more*";
                            }
                        }
                        if (allowSkipHint) {
                            addGap();
                            st << (isEnabled
                                       ? "Click to skip on **Apply & Reload** *(session only; disk untouched)*."
                                       : "**Not applied yet** -- click **Apply** below to take effect *(closing without Apply discards this change)*.");
                        } else if (!hasPrior) {
                            st << (s.origin == flywithlua::ScriptOrigin::Internal
                                       ? "*Core FlyWithLua internal module (`Internals/` -- read-only; loaded automatically at startup).*"
                                       : "*Loaded script (no registered macros or commands).*");
                        }
                        return st.str();
                    };

                    // Filleted index-card corner title tab (with compact origin badge) + tight top-right status unit + Markdown body
                    auto renderInspectorCardTooltip = [&](ImGuiID tipId, bool isHov, bool isClicked, bool allowClickToggle,
                                                          const std::string& cardTitle,
                                                          const std::string& shortPath,
                                                          flywithlua::ScriptOrigin origin,
                                                          int visibleWins, int totalWins,
                                                          const std::string& bodyMd,
                                                          const ImGui::TimedTooltip::TooltipConfig* tipCfg,
                                                          bool isLightCard) {
                        // Preserve ImGee 017a9ea text-change cooldown bypass for BeginStationaryTooltipProxy:
                        const std::string hashKey = cardTitle + "|" + shortPath + "|" +
                                                    std::to_string(static_cast<int>(origin)) + "|" +
                                                    std::to_string(visibleWins) + "|" + std::to_string(totalWins) + "|" +
                                                    (isLightCard ? "L|" : "D|") + bodyMd;
                        const ImGuiID curHash = ImHashStr(hashKey.c_str());
                        {
                            auto& ttState = ImGui::TimedTooltip::GetTooltipStateMap()[tipId];
                            if (isHov || ttState.is_displayed || ttState.hover_cycles > 0) {
                                if (ttState.last_text_hash != curHash) {
                                    ttState.last_text_hash = curHash;
                                    ttState.last_size = ImVec2(0.0f, 0.0f);
                                }
                            }
                        }

                        if (allowClickToggle && isClicked) {
                            ImGui::TimedTooltip::HandleTooltipClick(tipId, true, true, tipCfg);
                        }

                        if (!ImGui::TimedTooltip::BeginStationaryTooltipProxy(tipId, isHov, tipCfg)) {
                            return;
                        }

                        ImDrawList* dl = ImGui::GetWindowDrawList();
                        const ImVec2 winMin = ImGui::GetWindowPos();
                        const ImVec2 contentOrigin = ImGui::GetCursorScreenPos();
                        const float effScale = std::max(0.5f, ImGui::GetFontSize() / 16.0f);

                        ImFont* ttBold   = ImGui::GetFont(ImGui::ImFontRole::Bold);
                        ImFont* ttItalic = ImGui::GetFont(ImGui::ImFontRole::Italic);
                        ImFont* ttMono   = ImGui::GetFont(ImGui::ImFontRole::Monospace);

                        // Compact 1-letter folder origin badge(s) inside the filleted tab
                        // Subfolder Addons show paired [S] / [A] to match the [S] / [A] Subfolder Addons header.
                        const char* origBadgeLbl = "S";
                        ImVec4 origBadgeBg(0.145f, 0.388f, 0.922f, 1.0f); // #2563EB Scripts/
                        const char* origBadge2Lbl = nullptr;
                        ImVec4 origBadge2Bg(0.427f, 0.157f, 0.851f, 1.0f); // #6D28D9 Subfolder Addon
                        bool showExtraExternalPath = false;
                        if (origin == flywithlua::ScriptOrigin::SubfolderAddon) {
                            origBadgeLbl = "S";
                            origBadgeBg = ImVec4(0.145f, 0.388f, 0.922f, 1.0f);
                            origBadge2Lbl = "A";
                            origBadge2Bg = ImVec4(0.427f, 0.157f, 0.851f, 1.0f);
                        } else if (origin == flywithlua::ScriptOrigin::Internal) {
                            origBadgeLbl = "I";
                            origBadgeBg = ImVec4(0.278f, 0.333f, 0.412f, 1.0f); // #475569 Internals/
                        } else if (origin == flywithlua::ScriptOrigin::ManualRun) {
                            origBadgeLbl = "M";
                            origBadgeBg = ImVec4(0.059f, 0.463f, 0.431f, 1.0f); // #0F766E Run Manually
                            if (shortPath.rfind("Scripts (disabled)/", 0) == 0 ||
                                shortPath.rfind("Scripts (disabled)\\", 0) == 0) {
                                origBadge2Lbl = "D";
                                origBadge2Bg = ImVec4(0.706f, 0.325f, 0.035f, 1.0f); // #B45309 Scripts (disabled)/
                            }
                            showExtraExternalPath = !shortPath.empty();
                        }

                        // Measure body Markdown cleanly using ImGee's adaptive wrap-width & unbreakable-token rules,
                        // caching (bodyW, wrapWidth) per (tipId, curHash, effScale) to skip redundant dry-runs on Frame 2+.
                        struct CachedCardMeasure {
                            ImGuiID hash = 0;
                            float effScale = 0.0f;
                            float defaultWrapW = 0.0f;
                            float maxWrapW = 0.0f;
                            float bodyW = 0.0f;
                            float wrapW = 0.0f;
                        };
                        static std::unordered_map<ImGuiID, CachedCardMeasure> s_CardMeasureCache;
                        ImGui::MarkdownConfig mdCfg;
                        if (const ImGui::MarkdownConfig* base = ImGui::GetDefaultMarkdownConfig()) {
                            mdCfg = *base;
                        }
                        mdCfg.showCodeCopyButton = false;
                        float bodyW = 0.0f;
                        if (!bodyMd.empty()) {
                            auto& cm = s_CardMeasureCache[tipId];
                            const bool cacheValid =
                                (cm.hash == curHash &&
                                 std::fabs(cm.effScale - effScale) < 0.001f &&
                                 std::fabs(cm.defaultWrapW - tipCfg->default_wrap_width) < 0.5f &&
                                 std::fabs(cm.maxWrapW - tipCfg->max_wrap_width) < 0.5f &&
                                 cm.bodyW > 0.0f);
                            if (cacheValid) {
                                bodyW = cm.bodyW;
                                mdCfg.wrapWidth = cm.wrapW;
                            } else {
                                float targetW = tipCfg->default_wrap_width * effScale;
                                const float maxW = tipCfg->max_wrap_width * effScale;
                                ImGui::MarkdownConfig resolvedMd = mdCfg;
                                ImGui::ResolveMarkdownConfigFonts(resolvedMd);
                                const float maxTokW = ImGui::TimedTooltip::Detail::MeasureMaxUnbreakableMarkdownTokenWidth(
                                    bodyMd.c_str(), ImGui::GetFont(), resolvedMd, effScale);
                                if (maxTokW > targetW) {
                                    targetW = std::min(std::ceil(maxTokW) + 6.0f * effScale, maxW);
                                }
                                ImGui::MarkdownConfig measureMd = mdCfg;
                                measureMd.wrapWidth = -1.0f;
                                ImVec2 rawBodySz = ImGui::MD::CalcMarkdownSize(tipId, 1, bodyMd, 0.0f, effScale, &measureMd);
                                const float orphanLimit = std::min(targetW * 1.12f, maxW);
                                if (rawBodySz.x <= orphanLimit) {
                                    bodyW = std::ceil(rawBodySz.x) + 4.0f * effScale;
                                    mdCfg.wrapWidth = std::min(std::max(targetW, bodyW), maxW);
                                } else {
                                    mdCfg.wrapWidth = targetW;
                                    ImVec2 wrappedSz = ImGui::MD::CalcMarkdownSize(tipId, 2, bodyMd, targetW, effScale, &mdCfg);
                                    bodyW = std::max(targetW, std::ceil(wrappedSz.x)) + 4.0f * effScale;
                                }
                                cm.hash = curHash;
                                cm.effScale = effScale;
                                cm.defaultWrapW = tipCfg->default_wrap_width;
                                cm.maxWrapW = tipCfg->max_wrap_width;
                                cm.bodyW = bodyW;
                                cm.wrapW = mdCfg.wrapWidth;
                            }
                        }

                        // Measure origin badge(s) + bold title inside filleted corner tab, plus optional top-right status unit
                        float origBadgeW = 0.0f;
                        float origBadge1W = 0.0f;
                        float origSlashW = 0.0f;
                        ImVec2 titleSz(0.0f, 0.0f);
                        if (ttBold) ImGui::ImGeeCompat::PushFont(ttBold);
                        origBadge1W = ImGui::Detail::CalcCapsuleWidth(origBadgeLbl, false);
                        origBadgeW = origBadge1W;
                        if (origBadge2Lbl != nullptr) {
                            origSlashW = ImGui::CalcTextSize(" / ").x;
                            origBadgeW += origSlashW + ImGui::Detail::CalcCapsuleWidth(origBadge2Lbl, false);
                        }
                        titleSz = ImGui::CalcTextSize(cardTitle.c_str());
                        if (ttBold) ImGui::PopFont();

                        ImVec2 pathSz(0.0f, 0.0f);
                        if (showExtraExternalPath) {
                            if (ttMono) ImGui::ImGeeCompat::PushFont(ttMono);
                            pathSz = ImGui::CalcTextSize(shortPath.c_str());
                            if (ttMono) ImGui::PopFont();
                        }

                        const bool hasStatus = (visibleWins > 0 || totalWins > 0);
                        const bool isOpenWin = (visibleWins > 0);
                        const bool hasHiddenCaption = (hasStatus && !isOpenWin);
                        const char* pillLabel = isOpenWin ? "WINDOW OPEN" : "WINDOW HIDDEN";
                        const char* hiddenCaption = "Hidden by script";
                        float pillW = 0.0f;
                        if (hasStatus) {
                            if (ttBold) ImGui::ImGeeCompat::PushFont(ttBold);
                            pillW = ImGui::Detail::CalcCapsuleWidth(pillLabel, true);
                            if (ttBold) ImGui::PopFont();
                        }
                        ImVec2 capSz(0.0f, 0.0f);
                        if (hasHiddenCaption) {
                            if (ttItalic) ImGui::PushFont(ttItalic, 12.0f);
                            capSz = ImGui::CalcTextSize(hiddenCaption);
                            if (ttItalic) ImGui::PopFont();
                        }

                        const float badgeGap = 6.0f * effScale;
                        const float tabPadR  = 12.0f * effScale;
                        const float tabPadB  = 5.0f * effScale;
                        const float tabRightX = contentOrigin.x + origBadgeW + badgeGap + titleSz.x + tabPadR;
                        const float tabBotY   = contentOrigin.y + titleSz.y + tabPadB;
                        const float titleTabInnerW = tabRightX - contentOrigin.x;

                        const float headerGap = 16.0f * effScale;
                        const float statusBlockW = std::max(pillW, capSz.x);
                        const float row1MinW = hasStatus ? (titleTabInnerW + headerGap + statusBlockW) : titleTabInnerW;
                        const float cardInnerW = std::max(bodyW, std::max(row1MinW, pathSz.x));
                        const float rightEdgeX = contentOrigin.x + cardInnerW;

                        // Draw filleted index-card corner title tab flush to top & left outer borders
                        const float winR = ImGui::GetStyle().WindowRounding;
                        float filletR = (winR > 1.0f) ? winR : (6.0f * effScale);
                        filletR = std::min(filletR, std::min((tabRightX - winMin.x) * 0.45f, (tabBotY - winMin.y) * 0.45f));
                        const ImVec4& bg = tipCfg->bg_color;
                        const ImVec4& bd = tipCfg->border_color;
                        const float tintT = isLightCard ? 0.17f : 0.24f;
                        const ImVec4 tabFill(
                            bg.x + (bd.x - bg.x) * tintT,
                            bg.y + (bd.y - bg.y) * tintT,
                            bg.z + (bd.z - bg.z) * tintT,
                            1.0f);
                        dl->AddRectFilled(
                            ImVec2(winMin.x + 0.5f, winMin.y + 0.5f),
                            ImVec2(tabRightX, tabBotY),
                            ImGui::GetColorU32(tabFill),
                            filletR,
                            ImDrawFlags_RoundCornersTopLeft | ImDrawFlags_RoundCornersBottomRight);
                        dl->PathClear();
                        dl->PathLineTo(ImVec2(winMin.x + 0.5f, tabBotY));
                        dl->PathArcTo(ImVec2(tabRightX - filletR, tabBotY - filletR), filletR, 3.14159265f * 0.5f, 0.0f, 12);
                        dl->PathLineTo(ImVec2(tabRightX, winMin.y + 0.5f));
                        dl->PathStroke(ImGui::GetColorU32(bd), ImDrawFlags_None, 1.6f * effScale);

                        // Top-left inside carved index-card tab: [Origin Badge(s)] + bold script name
                        const ImVec4 badgeFg(1.0f, 1.0f, 1.0f, 1.0f);
                        ImGui::SetCursorScreenPos(ImVec2(contentOrigin.x, contentOrigin.y - 0.5f * effScale));
                        if (ttBold) ImGui::ImGeeCompat::PushFont(ttBold);
                        ImGui::Badge(origBadgeLbl, origBadgeBg, &badgeFg);
                        if (origBadge2Lbl != nullptr) {
                            const float slashX = contentOrigin.x + origBadge1W;
                            ImGui::SetCursorScreenPos(ImVec2(slashX, contentOrigin.y));
                            ImGui::TextDisabled(" / ");
                            ImGui::SetCursorScreenPos(ImVec2(slashX + origSlashW, contentOrigin.y - 0.5f * effScale));
                            ImGui::Badge(origBadge2Lbl, origBadge2Bg, &badgeFg);
                        }
                        ImGui::SetCursorScreenPos(ImVec2(contentOrigin.x + origBadgeW + badgeGap, contentOrigin.y));
                        ImGui::TextUnformatted(cardTitle.c_str());
                        if (ttBold) ImGui::PopFont();

                        // Top-right cohesive status unit: bold pill + tightly tucked tiny italic caption
                        float statusBotY = contentOrigin.y;
                        if (hasStatus) {
                            const ImVec4 pillBg = isOpenWin ? ImVec4(0.13f, 0.55f, 0.30f, 1.0f)
                                                            : ImVec4(0.333f, 0.357f, 0.400f, 1.0f);
                            const ImVec4 pillFg(0.96f, 0.98f, 1.00f, 1.0f);
                            ImGui::SetCursorScreenPos(ImVec2(rightEdgeX - pillW, contentOrigin.y - 1.5f * effScale));
                            if (ttBold) ImGui::ImGeeCompat::PushFont(ttBold);
                            ImGui::Pill(pillLabel, pillBg, &pillFg);
                            if (ttBold) ImGui::PopFont();
                            statusBotY = ImGui::GetItemRectMax().y;
                            if (hasHiddenCaption) {
                                if (ttItalic) ImGui::PushFont(ttItalic, 12.0f);
                                ImGui::SetCursorScreenPos(ImVec2(rightEdgeX - capSz.x, statusBotY + 1.5f * effScale));
                                ImGui::TextDisabled("%s", hiddenCaption);
                                statusBotY = ImGui::GetItemRectMax().y;
                                if (ttItalic) ImGui::PopFont();
                            }
                        }

                        // Generous vertical breathing room below the tab's filleted bottom border (and status unit)
                        float nextY = std::max(tabBotY + 8.5f * effScale, statusBotY + 6.0f * effScale);

                        // Only show explicit path line for manual scripts outside Scripts/ & Internals/
                        if (showExtraExternalPath) {
                            ImGui::SetCursorScreenPos(ImVec2(contentOrigin.x, nextY));
                            if (ttMono) ImGui::ImGeeCompat::PushFont(ttMono);
                            ImGui::TextUnformatted(shortPath.c_str());
                            if (ttMono) ImGui::PopFont();
                            nextY = ImGui::GetItemRectMax().y + 5.0f * effScale;
                        }

                        // Ensure card width covers full header span even when body is shorter
                        ImGui::SetCursorScreenPos(ImVec2(contentOrigin.x, nextY));
                        ImGui::Dummy(ImVec2(cardInnerW, 0.0f));

                        // Body Markdown (teal Macro pill + 2-column GFM command table + tighter footer)
                        if (!bodyMd.empty()) {
                            ImGui::SetCursorScreenPos(ImVec2(contentOrigin.x, nextY));
                            mdCfg.wrapWidth = cardInnerW;
                            ImGui::MarkdownExt(bodyMd.c_str(), bodyMd.size(), &mdCfg, false);
                        }

                        ImGui::TimedTooltip::EndStationaryTooltip(tipId);
                    };

                    // Collapsible section ("zippie") header in crisp 15px boldFont using ImGee::DrawPulldownArrow
                    bool drewFirstSection = false;
                    auto drawSectionHeader = [&](const char* id, const char* title, size_t count, bool& isOpen,
                                                 const ImVec4& accentText, ImU32 bandBg, ImU32 bandBgHov,
                                                 float* outSectionTopY = nullptr,
                                                 const char* rightBtnLabel = nullptr, bool* rightBtnClicked = nullptr,
                                                 const char* rightBtnTip = nullptr,
                                                 const char* originBadgeLbl = nullptr,
                                                 const ImVec4& originBadgeBg = ImVec4(0.0f, 0.0f, 0.0f, 0.0f),
                                                 const char* subBadgeLbl = nullptr,
                                                 const ImVec4& subBadgeBg = ImVec4(0.0f, 0.0f, 0.0f, 0.0f),
                                                 const char* sectionDescMd = nullptr) {
                        if (drewFirstSection) {
                            ImGui::Dummy(ImVec2(0.0f, 5.0f));
                        }
                        drewFirstSection = true;
                        if (outSectionTopY) {
                            *outSectionTopY = ImGui::GetCursorPosY();
                        }

                        if (boldFont) pushMenuFont(boldFont);
                        const float hdrFontSz = ImGui::GetFontSize();
                        const float availW = ImGui::GetContentRegionAvail().x;
                        const float hdrH = ImGui::GetTextLineHeight() + 8.0f;
                        const ImVec2 pMin = ImGui::GetCursorScreenPos();
                        const ImVec2 pMax(pMin.x + availW, pMin.y + hdrH);
                        if (boldFont) ImGui::PopFont();

                        float rightReserve = 0.0f;
                        if (rightBtnLabel) {
                            rightReserve = ImGui::CalcTextSize(rightBtnLabel).x + 20.0f;
                        }

                        ImGui::PushID(id);
                        const bool wasOpen = isOpen;
                        if (ImGui::InvisibleButton("##SecToggle", ImVec2(std::max(40.0f, availW - rightReserve), hdrH))) {
                            isOpen = !isOpen;
                            if (!wasOpen && isOpen) {
                                mPendingScrollToSection = id;
                                mPendingScrollFrames = 1;
                            }
                        }
                        const bool hov = ImGui::IsItemHovered();
                        if (hov) {
                            ImGui::Detail::SetActiveMouseCursor(ImGuiMouseCursor_Hand);
                        }
                        if (sectionDescMd && *sectionDescMd) {
                            std::ostringstream secTip;
                            secTip << "**" << title << "** (" << count << ")\n\n"
                                   << sectionDescMd << "\n\n"
                                   << (isOpen ? "*Click to hide these scripts from the list.*"
                                              : "*Click to show these scripts in the list.*");
                            ImGui::TimedTooltip::TextMD("%s", secTip.str().c_str());
                        }
                        ImDrawList* dl = ImGui::GetWindowDrawList();
                        dl->AddRectFilled(pMin, pMax, hov ? bandBgHov : bandBg, 3.0f);

                        // ImGee built-in vector arrow (down when open, right when collapsed)
                        const float arrowScale = 0.80f;
                        const ImVec2 arrowPos(pMin.x + 6.0f, pMin.y + (hdrH - hdrFontSz * arrowScale) * 0.5f);
                        ImGui::DrawPulldownArrow(dl, arrowPos, ImGui::GetColorU32(accentText),
                                                 isOpen ? ImGuiDir_Down : ImGuiDir_Right, hdrFontSz, arrowScale);

                        if (boldFont) pushMenuFont(boldFont);
                        const float textY = pMin.y + (hdrH - ImGui::GetTextLineHeight()) * 0.5f;
                        float cursorX = pMin.x + 8.0f + hdrFontSz * 1.05f;
                        if (originBadgeLbl && *originBadgeLbl) {
                            const ImVec4 badgeFg(1.0f, 1.0f, 1.0f, 1.0f);
                            const float badgeW = ImGui::Detail::CalcCapsuleWidth(originBadgeLbl, false);
                            ImGui::SetCursorScreenPos(ImVec2(cursorX, textY - 0.5f));
                            ImGui::Badge(originBadgeLbl, originBadgeBg, &badgeFg);
                            cursorX += badgeW;
                            if (subBadgeLbl && *subBadgeLbl) {
                                cursorX += 3.0f;
                                ImGui::SetCursorScreenPos(ImVec2(cursorX, textY));
                                ImGui::TextDisabled("/");
                                cursorX += ImGui::CalcTextSize("/").x + 3.0f;
                                const float subW = ImGui::Detail::CalcCapsuleWidth(subBadgeLbl, false);
                                ImGui::SetCursorScreenPos(ImVec2(cursorX, textY - 0.5f));
                                ImGui::Badge(subBadgeLbl, subBadgeBg, &badgeFg);
                                cursorX += subW;
                            }
                            cursorX += 6.0f;
                        }
                        ImGui::SetCursorScreenPos(ImVec2(cursorX, textY));
                        ImGui::TextColored(accentText, "%s", title);
                        if (boldFont) ImGui::PopFont();

                        ImGui::SameLine(0.0f, 6.0f);
                        ImGui::SetCursorScreenPos(ImVec2(ImGui::GetCursorScreenPos().x,
                                                         pMin.y + (hdrH - ImGui::GetTextLineHeight()) * 0.5f));
                        ImGui::TextDisabled("(%zu)", count);

                        if (rightBtnLabel && rightBtnClicked) {
                            ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(6.0f, 2.0f));
                            const float bw = ImGui::CalcTextSize(rightBtnLabel).x + 12.0f;
                            const float bh = ImGui::GetFrameHeight();
                            ImGui::SetCursorScreenPos(ImVec2(pMax.x - bw - (scHasScrollbar ? 14.0f : 5.0f), pMin.y + (hdrH - bh) * 0.5f));
                            *rightBtnClicked = ImGui::ButtonLink(rightBtnLabel);
                            if (rightBtnTip) {
                                ImGui::TimedTooltip::TextMD("%s", rightBtnTip);
                            }
                            ImGui::PopStyleVar();
                        }
                        ImGui::SetCursorScreenPos(ImVec2(pMin.x, pMax.y + 2.0f));
                        ImGui::Dummy(ImVec2(0.0f, 0.0f));
                        ImGui::PopID();
                    };

                    // Auto-scroll newly expanded bottom zippie sections directly into view inside the scroll pane
                    // (waits 1 frame after expansion so bodyH has already grown to its new target height).
                    auto maybeScrollExpandedSection = [&](const char* id, float secTopY) {
                        if (mPendingScrollToSection == id) {
                            if (mPendingScrollFrames > 0) {
                                --mPendingScrollFrames;
                                return;
                            }
                            const float secBotY = ImGui::GetCursorPosY();
                            const float scrollY = ImGui::GetScrollY();
                            const float viewH   = ImGui::GetWindowHeight();
                            if (secBotY > scrollY + viewH) {
                                const float targetY = std::min(secTopY, std::max(0.0f, secBotY - viewH + 12.0f));
                                ImGui::SetScrollY(targetY);
                            }
                            mPendingScrollToSection.clear();
                        }
                    };

                    int rowCounter = 0;
                    const int numCols = 1 + (showDescCol ? 1 : 0) + 1;

                    auto drawScriptRows = [&](const std::vector<const flywithlua::LoadedScriptSummary*>& list, bool allowCheckbox) {
                        if (list.empty()) return;
                        if (ImGui::BeginTable("##SecRows", numCols, ImGuiTableFlags_SizingFixedFit | ImGuiTableFlags_BordersInnerH)) {
                            ImGui::TableSetupColumn("Script", showDescCol ? ImGuiTableColumnFlags_WidthFixed : ImGuiTableColumnFlags_WidthStretch,
                                                    showDescCol ? nameColW : 0.0f);
                            if (showDescCol) {
                                ImGui::TableSetupColumn("Description", ImGuiTableColumnFlags_WidthStretch);
                            }
                            ImGui::TableSetupColumn("Actions", ImGuiTableColumnFlags_WidthFixed, actionsColW);

                            for (const auto* sp : list) {
                                const auto& s = *sp;
                                ImGui::PushID(rowCounter++);
                                ImGui::TableNextRow();
                                ImGui::TableSetColumnIndex(0);

                                ImGui::Indent(8.0f);
                                ImGui::AlignTextToFramePadding();

                                bool enabled = (mPendingSkipKeys.find(s.key) == mPendingSkipKeys.end());
                                const std::string rawName = enabled ? s.displayName : (s.displayName + " (skip)");
                                if (allowCheckbox) {
                                    const float chkOverhead = std::floor(ImGui::GetFontSize() * ImGui::GetDefaultCheckboxScale()) +
                                                              ImGui::GetStyle().ItemInnerSpacing.x + 4.0f;
                                    const float onceTagW = s.runningOnce
                                                               ? (ImGui::Detail::CalcCapsuleWidth("ONCE", false) + 6.0f)
                                                               : 0.0f;
                                    const float winTagW = (s.visibleWindowCount > 0) ? (ImGui::CalcTextSize("[WIN]").x + 6.0f) : 0.0f;
                                    const float nameAvail = std::max(40.0f, ImGui::GetContentRegionAvail().x - chkOverhead - onceTagW - winTagW);
                                    const std::string shownName = ellipsizeToWidth(rawName, nameAvail);
                                    const std::string chkLabel = shownName + "###ScChk";

                                    ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(2.0f, 1.0f));
                                    const bool pushedSkipCol = !enabled;
                                    if (pushedSkipCol) {
                                        ImGui::PushStyleColor(ImGuiCol_Text, ImVec4(0.95f, 0.72f, 0.30f, 0.90f));
                                    }
                                    if (ImGui::MouseWheelCheckbox(chkLabel.c_str(), &enabled, ImGuiMouseCursor_Hand)) {
                                        if (enabled) {
                                            mPendingSkipKeys.erase(s.key);
                                            mPendingPersistSkipKeys.erase(s.key);
                                        } else {
                                            mPendingSkipKeys.insert(s.key);
                                            if (s.persistentDisabled) {
                                                mPendingPersistSkipKeys.insert(s.key);
                                            }
                                        }
                                    }
                                    if (pushedSkipCol) {
                                        ImGui::PopStyleColor();
                                    }
                                    ImGui::PopStyleVar();
                                    const std::string tipBody = buildScriptTooltipBody(s, true, enabled);
                                    const std::string shortPath = flywithlua::ShortenPluginPathsInMessage(s.fullPath);
                                    renderInspectorCardTooltip(
                                        ImGui::GetItemID(),
                                        ImGui::TimedTooltip::Detail::IsTooltipTargetItemHovered(),
                                        false, false,
                                        s.displayName, shortPath, s.origin, s.visibleWindowCount, s.totalWindowCount,
                                        tipBody, pickRowTipCfg(s, enabled), enabled);

                                    if (s.runningOnce) {
                                        ImGui::SameLine(0.0f, 5.0f);
                                        const ImVec4 onceBg(0.76f, 0.50f, 0.08f, 1.0f);
                                        const ImVec4 onceFg(1.0f, 1.0f, 1.0f, 1.0f);
                                        if (boldFont) pushMenuFont(boldFont);
                                        ImGui::Badge("ONCE", onceBg, &onceFg);
                                        if (boldFont) ImGui::PopFont();
                                        ImGui::TimedTooltip::TextMD(
                                            s.persistentDisabled
                                                ? "**Running Once (This Session Only)**\n\nMarked disabled in settings -- returns to **Skipped / Disabled** on next reload or restart."
                                                : "**Running Once (This Session Only)**\n\nReturns to **Skipped / Disabled** on next reload.");
                                    }
                                    if (s.visibleWindowCount > 0) {
                                        ImGui::SameLine(0.0f, 5.0f);
                                        ImGui::TextColored(ImVec4(0.45f, 0.90f, 0.58f, 1.0f), "[WIN]");
                                    }
                                } else {
                                    const float nameAvail = ImGui::GetContentRegionAvail().x;
                                    const std::string shownName = ellipsizeToWidth(rawName, nameAvail);
                                    const ImVec4 intCol(0.76f, 0.80f, 0.86f, 0.88f);
                                    ImGui::TextLink(shownName, &intCol);
                                    const bool intHov = ImGui::TimedTooltip::Detail::IsTooltipTargetItemHovered();
                                    const bool intClk = ImGui::IsItemClicked();
                                    const std::string tipBody = buildScriptTooltipBody(s, false, true);
                                    const std::string shortPath = flywithlua::ShortenPluginPathsInMessage(s.fullPath);
                                    renderInspectorCardTooltip(
                                        ImGui::GetID("##ScIntTip"), intHov, intClk, true,
                                        s.displayName, shortPath, s.origin, s.visibleWindowCount, s.totalWindowCount,
                                        tipBody, pickRowTipCfg(s, true), true);
                                }
                                ImGui::Unindent(8.0f);

                                int colIdx = 1;
                                if (showDescCol) {
                                    ImGui::TableSetColumnIndex(colIdx++);
                                    ImGui::AlignTextToFramePadding();
                                    const std::string sub = getInlineSubtitle(s);
                                    if (!sub.empty()) {
                                        const float descAvail = ImGui::GetContentRegionAvail().x;
                                        const std::string shownDesc = ellipsizeToWidth(sub, descAvail);
                                        const ImVec4 descCol(0.58f, 0.69f, 0.82f, 0.90f);
                                        ImGui::TextLink(shownDesc, &descCol);
                                        const bool descHov = ImGui::TimedTooltip::Detail::IsTooltipTargetItemHovered();
                                        const bool descClk = ImGui::IsItemClicked();
                                        const std::string tipBody = buildScriptTooltipBody(s, allowCheckbox, enabled);
                                        const std::string shortPath = flywithlua::ShortenPluginPathsInMessage(s.fullPath);
                                        renderInspectorCardTooltip(
                                            ImGui::GetID("##ScDescTip"), descHov, descClk, true,
                                            s.displayName, shortPath, s.origin, s.visibleWindowCount, s.totalWindowCount,
                                            tipBody, pickRowTipCfg(s, enabled), enabled);
                                    }
                                }

                                {
                                    ImGui::TableSetColumnIndex(colIdx);
                                    const bool hasWindow    = (s.totalWindowCount > 0);
                                    const size_t cmdCount   = !s.commandInfos.empty() ? s.commandInfos.size() : s.commands.size();
                                    const bool canCmdMenu   = (cmdCount > 1);
                                    const bool canClose     = (s.visibleWindowCount > 0);
                                    const bool canFocus     = (s.visibleWindowCount > 0 && !canCmdMenu);
                                    const bool canSwitchOff = (!hasWindow && s.openActionMacroIndex >= 0 &&
                                                               s.openActionIsSwitch && s.openActionChecked);
                                    const bool canOpen      = (!canClose && !canSwitchOff && (hasWindow || s.openActionMacroIndex >= 0));
                                    const bool canRunCmd    = (!canClose && !canOpen && !canSwitchOff && cmdCount == 1);

                                    if (allowCheckbox && !enabled) {
                                        ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(6.0f, 2.0f));
                                        const float togH = std::floor(ImGui::GetFontSize() * 0.78f + 0.5f);
                                        const float togW = std::floor(togH * 1.90f + 0.5f);
                                        const float keepOffW = togW + ImGui::GetStyle().ItemInnerSpacing.x +
                                                               ImGui::CalcTextSize("Keep Off").x + 4.0f;
                                        const float colAvailW = ImGui::GetContentRegionAvail().x;
                                        if (colAvailW > keepOffW + actRightBerth) {
                                            ImGui::SetCursorPosX(ImGui::GetCursorPosX() + (colAvailW - keepOffW - actRightBerth));
                                        }
                                        bool wantKeepOff = (mPendingPersistSkipKeys.find(s.key) != mPendingPersistSkipKeys.end());
                                        const bool pushedKeepOffCol = wantKeepOff;
                                        if (pushedKeepOffCol) {
                                            ImGui::PushStyleColor(ImGuiCol_Text, ImVec4(0.98f, 0.78f, 0.34f, 1.0f));
                                        }
                                        if (ImGui::ToggleButton("Keep Off##ScPendingKeepOff", &wantKeepOff)) {
                                            if (wantKeepOff) mPendingPersistSkipKeys.insert(s.key);
                                            else mPendingPersistSkipKeys.erase(s.key);
                                        }
                                        if (pushedKeepOffCol) {
                                            ImGui::PopStyleColor();
                                        }
                                        ImGui::TimedTooltip::TextMD(
                                            wantKeepOff
                                                ? "**Keep Off across restarts**\n\nWill be marked disabled in settings when you click **Apply** *(script file itself is untouched)*.\n\nSlide **OFF** for session-only skip."
                                                : "**Keep Off across restarts**\n\nCurrently set to **session-only** skip.\n\nSlide **ON** to mark this script disabled in settings across X-Plane restarts *(script file itself is untouched)*.");
                                        ImGui::PopStyleVar();
                                    } else if (canFocus || canOpen || canSwitchOff || canClose || canRunCmd || canCmdMenu) {
                                        ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(6.0f, 2.0f));
                                        const float fontSz = ImGui::GetFontSize();
                                        const float cmdsBtnW = ImGui::CalcTextSize("Cmds").x + 12.0f + fontSz * 0.90f;
                                        const float singleActW = std::max(ImGui::CalcTextSize("Open").x,
                                                                          std::max(ImGui::CalcTextSize("Run").x, ImGui::CalcTextSize("Close").x)) + 12.0f;
                                        const float primaryW = canFocus ? (ImGui::CalcTextSize("Focus").x + 12.0f)
                                                             : ((canOpen || canSwitchOff || canRunCmd) ? singleActW : 0.0f);
                                        const float closeW   = canClose ? singleActW : 0.0f;
                                        const float cmdsW    = canCmdMenu ? cmdsBtnW : 0.0f;
                                        int btnSlots = 0;
                                        if (cmdsW > 0.0f) ++btnSlots;
                                        if (primaryW > 0.0f) ++btnSlots;
                                        if (closeW > 0.0f) ++btnSlots;
                                        const float totalBtnW = cmdsW + primaryW + closeW + (btnSlots > 1 ? 4.0f * static_cast<float>(btnSlots - 1) : 0.0f);
                                        const float colAvailW = ImGui::GetContentRegionAvail().x;
                                        if (colAvailW > totalBtnW + actRightBerth) {
                                            ImGui::SetCursorPosX(ImGui::GetCursorPosX() + (colAvailW - totalBtnW - actRightBerth));
                                        }

                                        bool needSameLine = false;
                                        if (canCmdMenu) {
                                            const bool subOpen = ImGui::IsPopupOpen("##ScCmdSubPopup");
                                            if (ImGui::ButtonLink("Cmds   ##ScCmdMenuBtn", ImVec2(cmdsBtnW, 0.0f))) {
                                                ImGui::OpenPopupAtItem("##ScCmdSubPopup", ImGuiPopupAnchor_BelowItem, ImGuiPopupAlign_Right);
                                            }
                                            const ImVec2 cbMin = ImGui::GetItemRectMin();
                                            const ImVec2 cbMax = ImGui::GetItemRectMax();
                                            ImGui::DrawPulldownArrow(
                                                ImGui::GetWindowDrawList(),
                                                ImVec2(cbMax.x - fontSz * 0.95f - 4.0f, cbMin.y + (cbMax.y - cbMin.y - fontSz * 0.80f) * 0.5f),
                                                ImGui::GetColorU32(ImGuiCol_Text),
                                                subOpen ? ImGuiDir_Up : ImGuiDir_Down, fontSz, 0.80f);
                                            ImGui::TimedTooltip::TextMD("Pick one of this script's **%zu** registered commands to run.", cmdCount);
                                            if (ImGui::BeginAnchoredPopup("##ScCmdSubPopup")) {
                                                auto escTipMd = [](const std::string& raw) -> std::string {
                                                    std::string out;
                                                    out.reserve(raw.size());
                                                    for (char ch : raw) {
                                                        if (ch == '<') out += "&lt;";
                                                        else if (ch == '>') out += "&gt;";
                                                        else out.push_back(ch);
                                                    }
                                                    return out;
                                                };
                                                const ImVec4 cmdBadgeBg(0.153f, 0.224f, 0.322f, 1.0f); // #273952 steel-indigo
                                                const ImVec4 cmdBadgeFg(0.902f, 0.945f, 1.000f, 1.0f); // #E6F1FF ice-white
                                                const ImVec4 cmdDescFg(0.992f, 0.643f, 0.686f, 1.0f);  // #FDA4AF warm rose

                                                ImGui::TextDisabled("Run Command:");
                                                ImGui::Separator();
                                                const size_t n = !s.commandInfos.empty() ? s.commandInfos.size() : s.commands.size();
                                                bool anyDesc = false;
                                                if (!s.commandInfos.empty()) {
                                                    for (size_t ci = 0; ci < n; ++ci) {
                                                        if (!s.commandInfos[ci].description.empty()) {
                                                            anyDesc = true;
                                                            break;
                                                        }
                                                    }
                                                }
                                                const int colCount = anyDesc ? 2 : 1;
                                                ImGui::PushStyleVar(ImGuiStyleVar_CellPadding, ImVec2(6.0f, 3.0f));
                                                if (ImGui::BeginTable("##ScCmdSubTbl", colCount, ImGuiTableFlags_SizingFixedFit | ImGuiTableFlags_NoPadOuterX)) {
                                                    ImGui::TableSetupColumn("Col0", ImGuiTableColumnFlags_WidthFixed);
                                                    if (anyDesc) {
                                                        ImGui::TableSetupColumn("Col1", ImGuiTableColumnFlags_WidthFixed);
                                                    }
                                                    const float rowH = ImGui::GetTextLineHeight() + 4.0f;
                                                    for (size_t ci = 0; ci < n; ++ci) {
                                                        const std::string& cn = !s.commandInfos.empty() ? s.commandInfos[ci].name : s.commands[ci];
                                                        const std::string& cd = !s.commandInfos.empty() ? s.commandInfos[ci].description : std::string();
                                                        ImGui::TableNextRow();
                                                        ImGui::PushID(static_cast<int>(ci));
                                                        ImGui::TableSetColumnIndex(0);
                                                        const bool picked = ImGui::Selectable(
                                                            "##ScCmdRow", false,
                                                            ImGuiSelectableFlags_SpanAllColumns | ImGuiSelectableFlags_AllowOverlap,
                                                            ImVec2(0.0f, rowH));
                                                        if (ImGui::IsItemHovered()) {
                                                            ImGui::Detail::SetActiveMouseCursor(ImGuiMouseCursor_Hand);
                                                        }
                                                        std::ostringstream rtip;
                                                        rtip << "**Run Command**\n\n";
                                                        if (!cd.empty()) {
                                                            rtip << "<color=#881337><b>" << escTipMd(cd) << "</b></color>\n\n";
                                                        }
                                                        rtip << "<big><badge bg=#273952 fg=#E6F1FF mono>" << escTipMd(cn) << "</badge></big>";
                                                        ImGui::TimedTooltip::TextMD("%s", rtip.str().c_str());

                                                        ImGui::SameLine(0.0f, 0.0f);
                                                        if (anyDesc) {
                                                            if (!cd.empty()) {
                                                                if (boldFont) pushMenuFont(boldFont);
                                                                ImGui::TextColored(cmdDescFg, "%s", cd.c_str());
                                                                if (boldFont) ImGui::PopFont();
                                                            }
                                                            ImGui::TableSetColumnIndex(1);
                                                        }
                                                        if (monoFont) ImGui::PushFont(monoFont, 17.0f);
                                                        ImGui::Badge(cn.c_str(), cmdBadgeBg, &cmdBadgeFg);
                                                        if (monoFont) ImGui::PopFont();

                                                        if (picked) {
                                                            gPendingScriptAction = PendingScriptAction::RunCommand;
                                                            gPendingScriptKey = cn;
                                                            ImGui::CloseCurrentPopup();
                                                            ImGui::PopID();
                                                            ImGui::EndTable();
                                                            ImGui::PopStyleVar();
                                                            ImGui::EndPopup();
                                                            goto doneCmdPopup;
                                                        }
                                                        ImGui::PopID();
                                                    }
                                                    ImGui::EndTable();
                                                }
                                                ImGui::PopStyleVar();
                                                ImGui::EndPopup();
                                            }
                                        doneCmdPopup:;
                                            needSameLine = true;
                                        }

                                        if (canFocus || canOpen) {
                                            if (needSameLine) ImGui::SameLine(0.0f, 4.0f);
                                            if (canFocus) {
                                                ImGui::PushStyleColor(ImGuiCol_Button, ImVec4(0.18f, 0.42f, 0.66f, 0.92f));
                                                ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.24f, 0.52f, 0.80f, 1.0f));
                                            }
                                            if (ImGui::ButtonLink(canFocus ? "Focus##ScAct" : "Open##ScAct",
                                                                  canFocus ? ImVec2(0.0f, 0.0f) : ImVec2(singleActW, 0.0f))) {
                                                gPendingScriptAction = PendingScriptAction::OpenOrFocus;
                                                gPendingScriptKey = s.key;
                                            }
                                            if (canFocus) {
                                                ImGui::PopStyleColor(2);
                                            }
                                            ImGui::TimedTooltip::TextMD(
                                                canFocus
                                                    ? "Bring this script's open window to the front."
                                                    : (hasWindow
                                                           ? "Unhide and focus this script's window."
                                                           : (s.openActionIsSwitch
                                                                  ? "Turn ON this script's switch macro."
                                                                  : "Activate this script's macro.")));
                                            needSameLine = true;
                                        } else if (canSwitchOff) {
                                            if (needSameLine) ImGui::SameLine(0.0f, 4.0f);
                                            ImGui::PushStyleColor(ImGuiCol_Button, ImVec4(0.18f, 0.42f, 0.66f, 0.92f));
                                            ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.24f, 0.52f, 0.80f, 1.0f));
                                            if (ImGui::ButtonLink("Off##ScSwitchOff", ImVec2(singleActW, 0.0f))) {
                                                gPendingScriptAction = PendingScriptAction::CloseWindows;
                                                gPendingScriptKey = s.key;
                                            }
                                            ImGui::PopStyleColor(2);
                                            ImGui::TimedTooltip::TextMD("This script's switch macro is currently **ON**.\n\nClick to turn it **OFF** (no reload).");
                                            needSameLine = true;
                                        } else if (canRunCmd) {
                                            if (needSameLine) ImGui::SameLine(0.0f, 4.0f);
                                            const std::string cmdName = !s.commandInfos.empty() ? s.commandInfos[0].name : s.commands[0];
                                            const std::string cmdDesc = !s.commandInfos.empty() ? s.commandInfos[0].description : std::string();
                                            if (ImGui::ButtonLink("Run##ScRunCmd", ImVec2(singleActW, 0.0f))) {
                                                gPendingScriptAction = PendingScriptAction::RunCommand;
                                                gPendingScriptKey = cmdName;
                                            }
                                            auto escTipMd = [](const std::string& raw) -> std::string {
                                                std::string out;
                                                out.reserve(raw.size());
                                                for (char ch : raw) {
                                                    if (ch == '<') out += "&lt;";
                                                    else if (ch == '>') out += "&gt;";
                                                    else out.push_back(ch);
                                                }
                                                return out;
                                            };
                                            std::ostringstream ctip;
                                            ctip << "**Run Command**\n\n";
                                            if (!cmdDesc.empty()) {
                                                ctip << "<color=#881337><b>" << escTipMd(cmdDesc) << "</b></color>\n\n";
                                            }
                                            ctip << "<big><badge bg=#273952 fg=#E6F1FF mono>" << escTipMd(cmdName) << "</badge></big>";
                                            ImGui::TimedTooltip::TextMD("%s", ctip.str().c_str());
                                            needSameLine = true;
                                        }
                                        if (canClose) {
                                            if (needSameLine) ImGui::SameLine(0.0f, 4.0f);
                                            if (ImGui::ButtonLink("Close##ScClose", ImVec2(singleActW, 0.0f))) {
                                                gPendingScriptAction = PendingScriptAction::CloseWindows;
                                                gPendingScriptKey = s.key;
                                            }
                                            ImGui::TimedTooltip::TextMD("Close this script's open window(s) immediately (no reload).");
                                        }
                                        ImGui::PopStyleVar();
                                    }
                                }
                                ImGui::PopID();
                            }
                            ImGui::EndTable();
                        }
                    };

                    // Scrollable section body pinned cleanly between the header and batch-apply footer
                    ImGui::PushStyleColor(ImGuiCol_ChildBg, ImVec4(0.0f, 0.0f, 0.0f, 0.0f));
                    const bool scBodyOpen = ImGui::BeginChild("##ScSectionsScroll", ImVec2(0.0f, bodyH), false, ImGuiWindowFlags_None);
                    ImGui::PopStyleColor();
                    if (scBodyOpen) {
                        const ImVec4 secAccent(0.72f, 0.85f, 1.00f, 1.0f);
                        const ImU32 secBg    = IM_COL32(46, 62, 84, 170);
                        const ImU32 secBgHov = IM_COL32(58, 78, 106, 210);

                        if (!scriptsSec.empty() || !addonsSec.empty()) {
                            float secTopY = 0.0f;
                            const ImVec4 scriptsBadgeBg(0.145f, 0.388f, 0.922f, 1.0f);
                            const ImVec4 addonsBadgeBg(0.427f, 0.157f, 0.851f, 1.0f);
                            drawSectionHeader("SecScripts", "Scripts/", scriptsSec.size() + addonsSec.size(), mSecScriptsOpen,
                                              secAccent, secBg, secBgHov, &secTopY,
                                              nullptr, nullptr, nullptr, "S", scriptsBadgeBg,
                                              nullptr, ImVec4(0.0f, 0.0f, 0.0f, 0.0f),
                                              "Scripts currently loaded from the `Scripts/` directory (including any 1-level subfolder add-ons inside it).");
                            if (mSecScriptsOpen) {
                                if (!scriptsSec.empty()) {
                                    drawScriptRows(scriptsSec, true);
                                }
                                if (!addonsSec.empty()) {
                                    float addTopY = 0.0f;
                                    ImGui::Indent(12.0f);
                                    drawSectionHeader("SecAddons", "Subfolder Addons", addonsSec.size(), mSecAddonsOpen,
                                                      ImVec4(0.80f, 0.78f, 1.00f, 1.0f),
                                                      IM_COL32(52, 52, 86, 155), IM_COL32(68, 66, 108, 195),
                                                      &addTopY,
                                                      nullptr, nullptr, nullptr,
                                                      "S", scriptsBadgeBg, "A", addonsBadgeBg,
                                                      "Self-contained 1-level subfolder add-ons inside `Scripts/<Subfolder>/` (and launcher stubs targeting add-ons in `Scripts (disabled)/`), each supporting independent SkunkCrafts Updater configs.");
                                    if (mSecAddonsOpen) {
                                        drawScriptRows(addonsSec, true);
                                        maybeScrollExpandedSection("SecAddons", addTopY);
                                    }
                                    ImGui::Unindent(12.0f);
                                }
                                maybeScrollExpandedSection("SecScripts", secTopY);
                            }
                        }
                        if (!manualSec.empty()) {
                            float secTopY = 0.0f;
                            drawSectionHeader("SecManual", "Run Manually", manualSec.size(), mSecManualOpen, secAccent, secBg, secBgHov, &secTopY,
                                              nullptr, nullptr, nullptr, "M", ImVec4(0.059f, 0.463f, 0.431f, 1.0f),
                                              nullptr, ImVec4(0.0f, 0.0f, 0.0f, 0.0f),
                                              "Scripts launched manually during this session via **Run File...** or `run_script()` (for example from `Scripts (disabled)/` or an external folder).");
                            if (mSecManualOpen) {
                                drawScriptRows(manualSec, true);
                                maybeScrollExpandedSection("SecManual", secTopY);
                            }
                        }
                        if (userScriptCount == 0 && skippedList.empty()) {
                            ImGui::Indent(8.0f);
                            ImGui::TextDisabled("(No user scripts currently loaded.)");
                            ImGui::Unindent(8.0f);
                        }

                        // Skipped / Disabled section (amber-tinted collapsible header with right-flush Load All)
                        if (!skippedList.empty()) {
                            float secTopY = 0.0f;
                            drawSectionHeader("SecSkipped", "Skipped / Disabled", skippedList.size(), mSecSkippedOpen,
                                              ImVec4(0.98f, 0.78f, 0.34f, 1.0f),
                                              IM_COL32(92, 68, 22, 165), IM_COL32(114, 84, 28, 205),
                                              &secTopY,
                                              nullptr, nullptr, nullptr,
                                              nullptr, ImVec4(0.0f, 0.0f, 0.0f, 0.0f),
                                              nullptr, ImVec4(0.0f, 0.0f, 0.0f, 0.0f),
                                              "Scripts currently skipped for this session or marked disabled in settings (script files themselves are untouched).");
                            if (mSecSkippedOpen) {
                                const float skipActColW = 216.0f + actRightBerth;
                                if (ImGui::BeginTable("##SecSkippedRows", 2, ImGuiTableFlags_SizingStretchProp | ImGuiTableFlags_BordersInnerH)) {
                                    ImGui::TableSetupColumn("Skipped", ImGuiTableColumnFlags_WidthStretch);
                                    ImGui::TableSetupColumn("Actions", ImGuiTableColumnFlags_WidthFixed, skipActColW);
                                    for (size_t i = 0; i < skippedList.size(); ++i) {
                                        const auto& sk = skippedList[i];
                                        ImGui::PushID(static_cast<int>(10000 + i));
                                        ImGui::TableNextRow();
                                        ImGui::TableSetColumnIndex(0);
                                        ImGui::Indent(8.0f);
                                        ImGui::AlignTextToFramePadding();
                                        bool wantEnable = (mPendingEnableKeys.find(sk.key) != mPendingEnableKeys.end());
                                        const float skChkOverhead = std::floor(ImGui::GetFontSize() * ImGui::GetDefaultCheckboxScale()) +
                                                                    ImGui::GetStyle().ItemInnerSpacing.x + 4.0f;
                                        const float skAvail = std::max(40.0f, ImGui::GetContentRegionAvail().x - skChkOverhead);
                                        const std::string skLabel = wantEnable ? (sk.displayName + " (re-enable)") : sk.displayName;
                                        const std::string skShown = ellipsizeToWidth(skLabel, skAvail);
                                        const std::string skChkLbl = skShown + "###ScSkipChk";
                                        ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(2.0f, 1.0f));
                                        ImGui::PushStyleColor(ImGuiCol_Text,
                                                              wantEnable ? ImVec4(0.45f, 0.90f, 0.58f, 1.0f)
                                                                         : (sk.isPersistent
                                                                                ? ImVec4(0.95f, 0.72f, 0.34f, 0.90f)
                                                                                : ImGui::GetStyleColorVec4(ImGuiCol_TextDisabled)));
                                        if (ImGui::MouseWheelCheckbox(skChkLbl.c_str(), &wantEnable, ImGuiMouseCursor_Hand)) {
                                            if (wantEnable) mPendingEnableKeys.insert(sk.key);
                                            else mPendingEnableKeys.erase(sk.key);
                                        }
                                        ImGui::PopStyleColor();
                                        ImGui::PopStyleVar();
                                        const std::string shortSk = flywithlua::ShortenPluginPathsInMessage(sk.fullPath);
                                        const auto* skTipCfg = wantEnable ? &infoNoteTipCfg : &darkCardTipCfg;
                                        const std::string skBody =
                                            wantEnable
                                                ? "**Not applied yet** -- click **Re-enable & Load** below to restore this script to `Scripts/` *(clears disabled state in settings; closing without applying discards this change)*."
                                                : (sk.isPersistent
                                                       ? "<color=#FBBF24><b>Disabled in settings</b></color> *(stays off across restarts; script file itself is untouched)*.\n\nCheck the box to **re-enable permanently**, slide <color=#FBBF24><b>Keep Off</b></color> off for session-only, or click **Run Once** to run for this session only."
                                                       : "<color=#FBBF24><b>Skipped</b></color> for this session *(script file itself is untouched)*.\n\nSlide **Keep Off** on to mark disabled in settings across restarts, check the box to **re-enable**, or click **Run Once** to load immediately.");
                                        renderInspectorCardTooltip(
                                            ImGui::GetItemID(),
                                            ImGui::TimedTooltip::Detail::IsTooltipTargetItemHovered(),
                                            false, false,
                                            sk.displayName, shortSk, sk.origin, 0, 0,
                                            skBody, skTipCfg, wantEnable);
                                        ImGui::Unindent(8.0f);

                                        ImGui::TableSetColumnIndex(1);
                                        ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(6.0f, 2.0f));
                                        const float togH = std::floor(ImGui::GetFontSize() * 0.78f + 0.5f);
                                        const float togW = std::floor(togH * 1.90f + 0.5f);
                                        const float remTogW = togW + ImGui::GetStyle().ItemInnerSpacing.x +
                                                              ImGui::CalcTextSize("Keep Off").x + 4.0f;
                                        const float runOnceW = ImGui::CalcTextSize("Run Once").x + 12.0f;
                                        const float totalW = remTogW + 10.0f + runOnceW;
                                        const float colW = ImGui::GetContentRegionAvail().x;
                                        if (colW > totalW + actRightBerth) {
                                            ImGui::SetCursorPosX(ImGui::GetCursorPosX() + (colW - totalW - actRightBerth));
                                        }
                                        bool isPers = sk.isPersistent;
                                        const bool pushedKeepOffCol = isPers;
                                        if (pushedKeepOffCol) {
                                            ImGui::PushStyleColor(ImGuiCol_Text, ImVec4(0.98f, 0.78f, 0.34f, 1.0f));
                                        }
                                        if (ImGui::ToggleButton("Keep Off##ScKeepOff", &isPers)) {
                                            flywithlua::SetSkippedScriptPersistent(sk.key, isPers);
                                        }
                                        if (pushedKeepOffCol) {
                                            ImGui::PopStyleColor();
                                        }
                                        ImGui::TimedTooltip::TextMD(
                                            isPers
                                                ? "**Keep Off across restarts**\n\nMarked disabled in settings so it stays off across X-Plane restarts *(script file itself is untouched)*.\n\nSlide **OFF** to switch back to session-only skip *(applies immediately)*."
                                                : "**Keep Off across restarts**\n\nSlide **ON** to mark this script disabled in settings across X-Plane restarts *(applies immediately; script file itself is untouched)*.");

                                        ImGui::SameLine(0.0f, 10.0f);
                                        ImGui::PushStyleColor(ImGuiCol_Button, ImVec4(0.18f, 0.42f, 0.66f, 0.92f));
                                        ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.24f, 0.52f, 0.80f, 1.0f));
                                        if (ImGui::ButtonLink("Run Once##ScRunSkippedOnce", ImVec2(runOnceW, 0.0f))) {
                                            gPendingScriptAction = PendingScriptAction::RunSkippedOnce;
                                            gPendingScriptKey = sk.key;
                                        }
                                        ImGui::PopStyleColor(2);
                                        ImGui::TimedTooltip::TextMD(
                                            sk.isPersistent
                                                ? "**Run Once (This Session Only)**\n\nLoads this script in-place (and opens its window if it has one) under **Run Manually** with an **ONCE** badge -- returns to **Skipped / Disabled** on next reload or restart."
                                                : "**Run Once (This Session Only)**\n\nLoads this script in-place (and opens its window if it has one) under **Run Manually** with an **ONCE** badge -- returns to **Skipped / Disabled** on next reload.");
                                        ImGui::PopStyleVar();
                                        ImGui::PopID();
                                    }
                                    ImGui::EndTable();
                                }
                                maybeScrollExpandedSection("SecSkipped", secTopY);
                            }
                        }

                        // Internals section (collapsed by default -- one click expands and auto-scrolls into view!)
                        if (!internalsSec.empty()) {
                            float secTopY = 0.0f;
                            drawSectionHeader("SecInternals", "Internals/ (Core -- read-only)", internalsSec.size(), mSecInternalsOpen,
                                              ImVec4(0.72f, 0.76f, 0.82f, 0.95f),
                                              IM_COL32(46, 52, 62, 160), IM_COL32(60, 68, 82, 200),
                                              &secTopY, nullptr, nullptr, nullptr, "I", ImVec4(0.278f, 0.333f, 0.412f, 1.0f),
                                              nullptr, ImVec4(0.0f, 0.0f, 0.0f, 0.0f),
                                              "Core FlyWithLua modules loaded automatically from `Internals/` at startup (read-only; cannot be skipped or quarantined).");
                            if (mSecInternalsOpen) {
                                drawScriptRows(internalsSec, false);
                                maybeScrollExpandedSection("SecInternals", secTopY);
                            }
                        }

                        mLastScriptsBodyH = std::max(40.0f, ImGui::GetCursorPosY() + 4.0f);
                    }
                    ImGui::EndChild();

                    // Pinned confirmation-style batch-apply footer when user has toggled checkboxes:
                    // Per-script Keep Off toggles sit right on each unchecked row; footer holds the warning + [Discard] [Apply...].
                    if (hasPendingBatch) {
                        ImGui::Separator();
                        const bool needsReload = !mPendingSkipKeys.empty();
                        const bool anyPersistSkip = !mPendingPersistSkipKeys.empty();
                        const float rightInset = 4.0f;
                        ImGui::TextColored(ImVec4(0.98f, 0.78f, 0.34f, 1.0f),
                                           needsReload
                                               ? "Not applied yet -- click Apply below, or closing will discard changes."
                                               : "Not applied yet -- click Re-enable & Load below, or closing will discard changes.");

                        char applyLbl[96];
                        if (needsReload && !mPendingEnableKeys.empty()) {
                            std::snprintf(applyLbl, sizeof(applyLbl),
                                          anyPersistSkip
                                              ? "Apply, Save & Reload (skip %zu, load %zu)##ScApplyBatch"
                                              : "Apply & Reload (skip %zu, load %zu)##ScApplyBatch",
                                          mPendingSkipKeys.size(), mPendingEnableKeys.size());
                        } else if (needsReload) {
                            std::snprintf(applyLbl, sizeof(applyLbl),
                                          anyPersistSkip
                                              ? "Apply, Save & Reload (skip %zu)##ScApplyBatch"
                                              : "Apply & Reload (skip %zu)##ScApplyBatch",
                                          mPendingSkipKeys.size());
                        } else {
                            std::snprintf(applyLbl, sizeof(applyLbl), "Re-enable & Load (%zu)##ScApplyBatch",
                                          mPendingEnableKeys.size());
                        }
                        const char* applyVisEnd = std::strstr(applyLbl, "##");
                        const float framePadX   = ImGui::GetStyle().FramePadding.x;
                        const float applyBtnW   = (applyVisEnd ? ImGui::CalcTextSize(applyLbl, applyVisEnd).x : ImGui::CalcTextSize(applyLbl).x) + framePadX * 2.0f;
                        const float discardBtnW = ImGui::CalcTextSize("Discard").x + framePadX * 2.0f;
                        const float btnPairGap  = 8.0f;
                        const float pairW       = discardBtnW + btnPairGap + applyBtnW;
                        const float availRowW   = ImGui::GetContentRegionAvail().x;
                        if (availRowW > pairW + rightInset) {
                            ImGui::SetCursorPosX(ImGui::GetCursorPosX() + (availRowW - pairW - rightInset));
                        }

                        if (ImGui::ButtonLink("Discard##ScResetBatch")) {
                            mPendingSkipKeys.clear();
                            mPendingEnableKeys.clear();
                            mPendingPersistSkipKeys.clear();
                        }
                        ImGui::TimedTooltip::TextMD("Discard all pending checkbox changes above without applying.");

                        ImGui::SameLine(0.0f, btnPairGap);
                        if (needsReload) {
                            ImGui::PushStyleColor(ImGuiCol_Button, ImVec4(0.62f, 0.38f, 0.08f, 0.95f));
                            ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.76f, 0.48f, 0.12f, 1.0f));
                        } else {
                            ImGui::PushStyleColor(ImGuiCol_Button, ImVec4(0.16f, 0.48f, 0.28f, 0.95f));
                            ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.22f, 0.60f, 0.36f, 1.0f));
                        }
                        if (ImGui::ButtonLink(applyLbl)) {
                            gPendingScriptsToSkip.assign(mPendingSkipKeys.begin(), mPendingSkipKeys.end());
                            gPendingScriptsToEnable.assign(mPendingEnableKeys.begin(), mPendingEnableKeys.end());
                            gPendingPersistSkipKeys.assign(mPendingPersistSkipKeys.begin(), mPendingPersistSkipKeys.end());
                            gPendingScriptAction = PendingScriptAction::ApplySessionChanges;
                            if (needsReload) {
                                gWantReopenScriptsPopover = true;
                                ImGui::CloseCurrentPopup();
                            }
                            mPendingSkipKeys.clear();
                            mPendingEnableKeys.clear();
                            mPendingPersistSkipKeys.clear();
                        }
                        ImGui::PopStyleColor(2);
                        ImGui::TimedTooltip::TextMD(
                            needsReload
                                ? (anyPersistSkip
                                       ? "**Apply, Save & Reload**\n\nApplies your unchecked scripts (marking rows with **Keep Off** ON as disabled in settings; script files themselves are untouched) and runs one clean **Reload Scripts**."
                                       : "**Apply & Reload (Session Only)**\n\nSkips unchecked scripts for this session *(script files themselves are untouched)* and runs one clean **Reload Scripts**.")
                                : "**Re-enable & Load**\n\nRestores checked scripts back into `Scripts/` (clearing any disabled state in settings) and loads them directly in-place without reloading other running scripts.");
                    }

                    if (bodyFont) ImGui::PopFont();
                    ImGui::EndStripMenu();
                } else {
                    if (GImGui) {
                        GImGui->NextWindowData.ClearFlags();
                    }
                    const ImGuiID scMenuId = (!mScStripState._slots_curr.empty())
                                                 ? mScStripState._slots_curr.back().menu_id
                                                 : ImGui::GetItemID();
                    if (gReopenScriptsPopoverNextFrame && scMenuId != 0) {
                        gReopenScriptsPopoverNextFrame = false;
                        char reopenPopId[64];
                        std::snprintf(reopenPopId, sizeof(reopenPopId), "##MenuStrip_%08X", static_cast<unsigned int>(scMenuId));
                        if (ImGui::OpenPopupAtItem(reopenPopId, stripCfg.anchor, stripCfg.align, 0, stripCfg.anchorGapY)) {
                            mScStripState.is_latched        = true;
                            mScStripState.active_menu_id    = scMenuId;
                            mScStripState.active_menu_index = 0;
                        }
                    }
                    const bool scTipAllowed = !mScStripState.is_latched && ImGui::IsItemHovered();
                    ImGui::TimedTooltip::TextMDProxy(scMenuId, scTipAllowed, "%s", scTipStr.c_str());
                }
            }

            if (!mScStripState._slots_curr.empty()) {
                row1LastBtnMin = mScStripState._slots_curr.back().rect_min;
                row1LastBtnMax = mScStripState._slots_curr.back().rect_max;
            }
            ImGui::EndMenuStrip();
        }

        // Right-aligned display mode toggles on Row 1: (*) Auto-scroll   (*) Wrap (flush right)
        {
            const float leftEndX = row1LastBtnMax.x - hostWinPos.x;
            const float rowTopY = row1LastBtnMin.y - hostWinPos.y;
            const float rowH = row1LastBtnMax.y - row1LastBtnMin.y;
            const float contentMaxX = ImGui::GetWindowContentRegionMax().x;

            if (smallFont) ImGui::PushFont(smallFont);
            ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(4.0f, 2.0f));
            const ImGuiStyle& st = ImGui::GetStyle();
            const float fontSz = ImGui::GetFontSize();
            const float smallH = ImGui::GetFrameHeight();
            const float togScale = (ImGui::ToggleButtonDetail::GetToggleConfig().scale > 0.0f)
                                       ? ImGui::ToggleButtonDetail::GetToggleConfig().scale
                                       : 0.78f;
            const float pillH = std::floor(fontSz * togScale + 0.5f);
            const float pillW = std::floor(pillH * 1.90f + 0.5f);
            const float autoScrollW = pillW + st.ItemInnerSpacing.x + ImGui::CalcTextSize("Auto-scroll").x;
            const float wrapW = pillW + st.ItemInnerSpacing.x + ImGui::CalcTextSize("Wrap").x;
            const float rightGap = 10.0f;
            const float rightGroupW = autoScrollW + rightGap + wrapW;

            const float rx = std::max(leftEndX + 10.0f, contentMaxX - rightGroupW);
            const float centeredY = rowTopY + std::max(0.0f, (rowH - smallH) * 0.5f);
            ImGui::SameLine(rx);
            ImGui::SetCursorPosY(centeredY);

            if (ImGui::ToggleButton("Auto-scroll##DevConAutoScroll", &mAutoScroll)) {
                flywithlua::scu::UpdatePrefInIniFile("DevConAutoScroll", mAutoScroll ? "1" : "0");
            }
            ImGui::TimedTooltip::TextMD(
                "**Auto-Scroll Log**\n\n"
                "Keep the log pinned to the newest line as new messages arrive.\n\n"
                "*Saved automatically in `fwl_prefs.ini`.*");

            ImGui::SameLine(0.0f, rightGap);
            ImGui::SetCursorPosY(centeredY);
            if (ImGui::ToggleButton("Wrap##DevConWrap", &mWrapLines)) {
                flywithlua::scu::UpdatePrefInIniFile("DevConWrap", mWrapLines ? "1" : "0");
            }
            ImGui::TimedTooltip::TextMD(
                "**Wrap Long Log Lines**\n\n"
                "When **ON**, wraps long lines neatly with hanging indent under the message column (no horizontal scrollbar).\n\n"
                "*Saved automatically in `fwl_prefs.ini`.*");

            ImGui::PopStyleVar();
            if (smallFont) ImGui::PopFont();
        }

        // --------------------------------------------------------------------
        // TOOLBAR ROW 2:
        //   Left:   Filter checkboxes (13px, unified 20px row height)
        //   Middle: Readable 16px text filter box + [x] clear button (capped at 195px)
        //   Right:  [Copy All (N) / Copy (N)] [Clear] flush right
        // --------------------------------------------------------------------
        if (smallFont) ImGui::PushFont(smallFont);
        ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(4.0f, 3.5f));
        const float row2BaseY = ImGui::GetCursorPosY() + 2.0f;
        const float row2Height = ImGui::GetFrameHeight();

        // Compact proportionate checkboxes (~14x14 matching 13px text) vertically centered on Row 2
        ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(2.0f, 0.5f));
        const float cbOffsetY = std::floor(std::max(0.0f, (row2Height - ImGui::GetFrameHeight()) * 0.5f));
        ImGui::SetCursorPosY(row2BaseY + cbOffsetY);

        char errLabel[48];
        std::snprintf(errLabel, sizeof(errLabel), "Errors (%zu)##flt_err", errCount);
        if (ImGui::CheckboxLink(errLabel, &mShowErrors)) {
            flywithlua::scu::UpdatePrefInIniFile("DevConShowErrors", mShowErrors ? "1" : "0");
        }
        ImGui::TimedTooltip::TextMD("Show or hide error lines (`FlyWithLua Error`, stack traces, prompt errors).");

        ImGui::SameLine(0.0f, 8.0f);
        ImGui::SetCursorPosY(row2BaseY + cbOffsetY);
        char warnLabel[48];
        std::snprintf(warnLabel, sizeof(warnLabel), "Warnings (%zu)##flt_warn", warnCount);
        if (ImGui::CheckboxLink(warnLabel, &mShowWarnings)) {
            flywithlua::scu::UpdatePrefInIniFile("DevConShowWarnings", mShowWarnings ? "1" : "0");
        }
        ImGui::TimedTooltip::TextMD("Show or hide warning & quarantine notices.");

        ImGui::SameLine(0.0f, 8.0f);
        ImGui::SetCursorPosY(row2BaseY + cbOffsetY);
        if (ImGui::CheckboxLink("Info##flt_info", &mShowInfo)) {
            flywithlua::scu::UpdatePrefInIniFile("DevConShowInfo", mShowInfo ? "1" : "0");
        }
        ImGui::TimedTooltip::TextMD("Show or hide informational log lines.");

        ImGui::SameLine(0.0f, 8.0f);
        ImGui::SetCursorPosY(row2BaseY + cbOffsetY);
        char replLabel[48];
        std::snprintf(replLabel, sizeof(replLabel), "Console I/O (%zu)##flt_repl", replCount);
        if (ImGui::CheckboxLink(replLabel, &mShowRepl)) {
            flywithlua::scu::UpdatePrefInIniFile("DevConShowRepl", mShowRepl ? "1" : "0");
        }
        ImGui::TimedTooltip::TextMD("Show or hide commands entered in the prompt below and their responses (Lua, DataRefs, `:help`, `:qt`).");
        ImGui::PopStyleVar(); // restore Row 2 FramePadding (4.0, 3.5)

        // Clamp active row selection to current filtered size
        const int filteredCount = static_cast<int>(filtered.size());
        if (filteredCount <= 0 || mSelStart < 0 || mSelStart >= filteredCount) {
            mSelStart = mSelEnd = mSelAnchor = -1;
        } else {
            if (mSelEnd >= filteredCount) mSelEnd = filteredCount - 1;
            if (mSelEnd < mSelStart) mSelEnd = mSelStart;
            if (mSelAnchor >= filteredCount) mSelAnchor = mSelEnd;
        }
        const bool hasSelection = (mSelStart >= 0 && mSelEnd >= mSelStart && mSelEnd < filteredCount);
        const size_t selectedCount = hasSelection ? static_cast<size_t>(mSelEnd - mSelStart + 1) : 0;

        {
            const float leftEndX = ImGui::GetItemRectMax().x - ImGui::GetWindowPos().x;
            const float contentMaxX = ImGui::GetWindowContentRegionMax().x;
            const float fontSz = ImGui::GetFontSize();
            const ImGuiStyle& st = ImGui::GetStyle();

            char copyVisibleLabel[32];
            if (hasSelection) {
                std::snprintf(copyVisibleLabel, sizeof(copyVisibleLabel), "Copy (%zu)", selectedCount);
            } else if (!filtered.empty()) {
                std::snprintf(copyVisibleLabel, sizeof(copyVisibleLabel), "Copy All (%zu)", filtered.size());
            } else {
                std::snprintf(copyVisibleLabel, sizeof(copyVisibleLabel), "Copy All");
            }

            // Right flush pair: [Copy All (N) / Copy (N)] [Clear]
            const float copyScale = (fontSz > 0.0f) ? (fontSz / 14.0f) : 1.0f;
            const float iconW = 10.0f * copyScale;
            const float iconGap = 4.0f * copyScale;
            const float copyW = iconW + iconGap +
                                std::max(ImGui::CalcTextSize(copyVisibleLabel).x, ImGui::CalcTextSize("Copied!").x) +
                                std::max(14.0f * copyScale, st.FramePadding.x * 2.0f);
            const float copyH = ImGui::GetFrameHeight();
            const float clearLogW = ImGui::CalcTextSize("Clear").x + st.FramePadding.x * 2.0f;
            const float actionGap = 6.0f;
            const float rightGroupW = copyW + actionGap + clearLogW;
            const float rightStartX = contentMaxX - rightGroupW;

            // Middle filter label (bright white matching checkboxes) + 16px input box + [x] clear button
            const float clearTxtW = 22.0f;
            const float clearTxtGap = 3.0f;
            const float filterLblGap = 5.0f;
            const float filterLblW = ImGui::CalcTextSize("Filter:").x;
            const float availMidW = rightStartX - (leftEndX + 10.0f) - 10.0f;
            const float filterW = std::clamp(availMidW - filterLblW - filterLblGap - clearTxtW - clearTxtGap, 100.0f, 220.0f);

            ImGui::SameLine(0.0f, 10.0f);
            ImGui::SetCursorPosY(row2BaseY + std::floor(std::max(0.0f, (row2Height - ImGui::GetTextLineHeight()) * 0.5f)));
            ImGui::TextUnformatted("Filter:");
            ImGui::SameLine(0.0f, filterLblGap);
            ImGui::SetCursorPosY(row2BaseY);
            if (smallFont) ImGui::PopFont(); // Render filter input at crisp 16px bodyFont!
            ImGui::PushStyleVar(ImGuiStyleVar_FramePadding, ImVec2(6.0f, 2.0f));
            flywithlua::DrawFilterInputWithHint(
                "##DevConSearch",
                "Type to filter log below...",
                mSearchBuf,
                sizeof(mSearchBuf),
                filterW,
                0,
                nullptr,
                nullptr,
                nullptr,
                std::max(10.0f, ImGui::GetFontSize() - 2.0f));
            mSearchItemId = ImGui::GetItemID();
            mLastSearchRectMin = ImGui::GetItemRectMin();
            mLastSearchRectMax = ImGui::GetItemRectMax();
            ImGui::TimedTooltip::TextMD("**Filter Log Entries**\n\nType any substring to filter the visible log lines below (case-insensitive).");

            ImGui::SameLine(0.0f, clearTxtGap);
            ImGui::SetCursorPosY(row2BaseY);
            const bool hasSearchText = (mSearchBuf[0] != '\0');
            const float filterRowH = ImGui::GetFrameHeight();
            if (flywithlua::DrawClearFilterButton(
                    "##ClearDevConSearch",
                    hasSearchText,
                    clearTxtW,
                    filterRowH,
                    "**Clear Log Text Filter**\n\nClears the filter text so all lines matching your active checkbox filters are shown.",
                    "**Clear Log Text Filter**  <pill bg=#555B66 fg=#F0F2F5>IDLE</pill>\n\nNo filter text is currently entered. Type in the box to the left to filter log lines, then click here to clear it.")) {
                mSearchBuf[0] = '\0';
            }
            ImGui::PopStyleVar();
            if (smallFont) ImGui::PushFont(smallFont);

            const float afterFilterX = ImGui::GetItemRectMax().x - ImGui::GetWindowPos().x;
            ImGui::SameLine(std::max(afterFilterX + 8.0f, rightStartX));
            ImGui::SetCursorPosY(row2BaseY);

            // Native ImGee v1.5.4 CopyButton with explicit custom idle tooltip + built-in "Copied!" flash
            char copyFullLabel[64];
            std::snprintf(copyFullLabel, sizeof(copyFullLabel), "%s##DevConCopyLog", copyVisibleLabel);

            std::string copyPayload;
            {
                bool pureReplSelection = (hasSelection && !mCopyTimestamps);
                if (pureReplSelection) {
                    for (int idx = mSelStart; idx <= mSelEnd; ++idx) {
                        if (filtered[static_cast<size_t>(idx)].severity != LogSeverity::ReplInput) {
                            pureReplSelection = false;
                            break;
                        }
                    }
                }
                std::ostringstream oss;
                auto appendLine = [&](const LogEntry& e, bool trailingNewline) {
                    if (e.severity == LogSeverity::Divider) {
                        if (mCopyTimestamps) {
                            oss << "--- " << e.text << " [" << e.timestamp << "] ---";
                        } else {
                            oss << "--- " << e.text << " ---";
                        }
                    } else {
                        if (mCopyTimestamps) {
                            oss << "[" << e.timestamp << "] ";
                        }
                        if (pureReplSelection && e.severity == LogSeverity::ReplInput) {
                            oss << StripReplPromptPrefix(e.text);
                        } else {
                            oss << EntryPlainText(e);
                        }
                    }
                    if (trailingNewline) {
                        oss << "\n";
                    }
                };
                if (hasSelection) {
                    if (selectedCount == 1) {
                        appendLine(filtered[static_cast<size_t>(mSelStart)], false);
                    } else {
                        for (int idx = mSelStart; idx <= mSelEnd; ++idx) {
                            appendLine(filtered[static_cast<size_t>(idx)], true);
                        }
                    }
                } else {
                    for (const auto& e : filtered) {
                        appendLine(e, true);
                    }
                }
                copyPayload = oss.str();
            }

            char copyTipBuf[512];
            const char* tsBadge = mCopyTimestamps
                                      ? "<badge=success>ON</badge>"
                                      : "<pill bg=#555B66 fg=#F0F2F5>OFF</pill>";
            if (hasSelection) {
                std::snprintf(
                    copyTipBuf, sizeof(copyTipBuf),
                    "**Copy Selected (%zu %s)**\n\n"
                    "Copies only the highlighted %s below. Click a selected line again or press `Esc` to clear selection.\n\n"
                    "Right-click this button to toggle timestamps: %s",
                    selectedCount,
                    selectedCount == 1 ? "line" : "lines",
                    selectedCount == 1 ? "line" : "lines",
                    tsBadge);
            } else {
                std::snprintf(
                    copyTipBuf, sizeof(copyTipBuf),
                    "**Copy All Visible Log Lines (%zu)**\n\n"
                    "Copies everything currently shown below (matching your active filters & search text, including Console I/O if checked).\n\n"
                    "*Tip:* Click any line (or `Shift+Click` a range) to select specific lines.\n"
                    "Right-click this button to toggle timestamps: %s",
                    filtered.size(),
                    tsBadge);
            }

            ImGui::CopyButton(copyFullLabel, copyPayload, 1.5f, ImVec2(copyW, copyH), copyTipBuf);
            if (ImGui::BeginPopupContextItem("##DevConCopyCtx")) {
                if (ImGui::IsWindowAppearing()) {
                    ImGui::TimedTooltip::ClearActiveTooltip();
                }
                if (ImGui::CheckboxLink("Include timestamps when copying##DevConCopyTS", &mCopyTimestamps)) {
                    flywithlua::scu::UpdatePrefInIniFile("DevConCopyTimestamps", mCopyTimestamps ? "1" : "0");
                }
                ImGui::EndPopup();
            }

            ImGui::SameLine(0.0f, actionGap);
            ImGui::SetCursorPosY(row2BaseY);
            if (ImGui::ButtonLink("Clear")) {
                ClearEntriesInternal();
                mSelStart = mSelEnd = mSelAnchor = -1;
            }
            ImGui::TimedTooltip::TextMD("Clear the in-memory Developer Console buffer (does not affect `Log.txt`).");
        }

        ImGui::PopStyleVar();
        if (smallFont) ImGui::PopFont();

        ImGui::Separator();

        // Prominent inline alert banner whenever the Lua engine is PAUSED or HALTED (0px height when running!)
        if (!flywithlua::LuaIsRunning) {
            const bool userPaused = gStoppedByUser;
            ImGui::PushStyleColor(ImGuiCol_ChildBg,
                                  userPaused ? ImVec4(0.30f, 0.24f, 0.08f, 0.90f)
                                             : ImVec4(0.36f, 0.08f, 0.09f, 0.92f));
            ImGui::PushStyleColor(ImGuiCol_Border,
                                  userPaused ? ImVec4(0.84f, 0.66f, 0.22f, 0.88f)
                                             : ImVec4(0.90f, 0.28f, 0.28f, 0.92f));
            ImGui::PushStyleVar(ImGuiStyleVar_ChildRounding, 4.0f);
            ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(10.0f, 5.0f));
            const float bannerH = ImGui::GetFrameHeight() + 10.0f;
            if (ImGui::BeginChild("##DevConHaltedBanner", ImVec2(0.0f, bannerH), true,
                                  ImGuiWindowFlags_NoScrollbar | ImGuiWindowFlags_NoScrollWithMouse)) {
                ImGui::AlignTextToFramePadding();
                if (userPaused) {
                    ImGui::TextColored(ImVec4(1.0f, 0.92f, 0.72f, 1.0f), "LUA ENGINE PAUSED");
                    ImGui::SameLine(0.0f, 8.0f);
                    ImGui::TextColored(ImVec4(0.94f, 0.84f, 0.62f, 0.95f), "-- Paused by user.");
                } else {
                    ImGui::TextColored(ImVec4(1.0f, 0.84f, 0.84f, 1.0f), "LUA ENGINE HALTED");
                    ImGui::SameLine(0.0f, 8.0f);
                    ImGui::TextColored(ImVec4(0.95f, 0.72f, 0.72f, 0.95f), "-- Scripts are paused.");
                }

                const char* primaryLbl   = userPaused ? "Resume Lua" : "Reload Scripts";
                const char* secondaryLbl = userPaused ? "Reload Scripts" : "Try Resume";
                const float primaryW   = ImGui::CalcTextSize(primaryLbl).x + ImGui::GetStyle().FramePadding.x * 2.0f + 10.0f;
                const float secondaryW = ImGui::CalcTextSize(secondaryLbl).x + ImGui::GetStyle().FramePadding.x * 2.0f + 6.0f;
                const float rightBtnsW = primaryW + ImGui::GetStyle().ItemSpacing.x + secondaryW;
                const float targetX = ImGui::GetWindowContentRegionMax().x - rightBtnsW;
                if (targetX > ImGui::GetCursorPosX() + 12.0f) {
                    ImGui::SameLine(targetX);
                } else {
                    ImGui::SameLine(0.0f, 12.0f);
                }

                ImGui::PushStyleColor(ImGuiCol_Button, ImVec4(0.16f, 0.52f, 0.28f, 0.96f));
                ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.22f, 0.64f, 0.35f, 1.0f));
                ImGui::PushStyleColor(ImGuiCol_ButtonActive, ImVec4(0.12f, 0.44f, 0.23f, 1.0f));
                if (userPaused) {
                    if (ImGui::ButtonLink("Resume Lua##HaltedBannerPrimary", ImVec2(primaryW, 0.0f))) {
                        gPendingAction = PendingAction::ResumeLua;
                    }
                    ImGui::PopStyleColor(3);
                    ImGui::TimedTooltip::TextMD(
                        "**Resume Lua Engine**\n\n"
                        "Resumes running your existing loaded Lua scripts cleanly right where they left off.");

                    ImGui::SameLine();
                    if (ImGui::ButtonLink("Reload Scripts##HaltedBannerSecondary", ImVec2(secondaryW, 0.0f))) {
                        flywithlua::EnqueueFollowupCommand(flywithlua::MyReloadScriptsCommand);
                    }
                    ImGui::TimedTooltip::TextMD(
                        "**Reload All Lua Scripts**\n\n"
                        "Restarts the Lua VM and reloads every script fresh from disk.");
                } else {
                    if (ImGui::ButtonLink("Reload Scripts##HaltedBannerPrimary", ImVec2(primaryW, 0.0f))) {
                        flywithlua::EnqueueFollowupCommand(flywithlua::MyReloadScriptsCommand);
                    }
                    ImGui::PopStyleColor(3);
                    ImGui::TimedTooltip::TextMD(
                        "**Reload All Lua Scripts** *(Recommended)*\n\n"
                        "Cleanly restarts the Lua VM and reloads every script in `Scripts/`.");

                    ImGui::SameLine();
                    if (ImGui::ButtonLink("Try Resume##HaltedBannerSecondary", ImVec2(secondaryW, 0.0f))) {
                        gPendingAction = PendingAction::ResumeLua;
                    }
                    ImGui::TimedTooltip::TextMD(
                        "**Try to Resume Lua Engine**\n\n"
                        "Clears the Lua stack and flips Lua back to running **without** reloading scripts. "
                        "Use **Reload Scripts** for a guaranteed clean restart after a script error.");
                }
            }
            ImGui::EndChild();
            ImGui::PopStyleVar(2);
            ImGui::PopStyleColor(2);
        }

        // --------------------------------------------------------------------
        // ZOOMABLE LOG VIEWPORT (Single-line Clipper OR Hanging-Indent Wrap)
        // --------------------------------------------------------------------
        // Bottom prompt bar stays at fixed 100% chrome scale (never zoomed) for predictable layout.
        // In Multi mode, auto-grow smoothly from 3 lines (~61px, matching the stacked [x]/[Up]/[Down] column)
        // up to 6 lines (~102px) as newlines are added, switching to a scrollbar at 7+ lines.
        int replLineCount = 1;
        for (const char* p = mReplBuf; *p != '\0'; ++p) {
            if (*p == '\n') ++replLineCount;
        }
        const int multiVisibleLines = std::clamp(replLineCount, 3, 6);
        const float stackBtnH = 19.0f;
        const float stackGapY = 2.0f;
        const float minMultiStackH = 3.0f * stackBtnH + 2.0f * stackGapY;
        const float replBoxH = mMultilineRepl
                                   ? std::max(minMultiStackH, ImGui::GetTextLineHeight() * static_cast<float>(multiVisibleLines) + ImGui::GetStyle().FramePadding.y * 2.0f)
                                   : ImGui::GetFrameHeight();
        const float footerHeight = replBoxH + ImGui::GetStyle().ItemSpacing.y + 5.0f;
        const ImGuiWindowFlags logFlags = mWrapLines ? ImGuiWindowFlags_None : ImGuiWindowFlags_HorizontalScrollbar;
        const float logTopScreenY = ImGui::GetCursorScreenPos().y;

        if (ImGui::BeginChild("##DevConLogRegion", ImVec2(0.0f, -footerHeight), true, logFlags)) {
            ImGui::SetWindowFontScale(mChromeState.contentZoom);
            ImFont* logFont = replFont ? replFont : monoFont;
            if (logFont) {
                ImGui::PushFont(logFont, 15.0f);
            }

            auto colorForSeverity = [](LogSeverity sev) -> ImVec4 {
                switch (sev) {
                    case LogSeverity::Error:      return ImVec4(1.0f, 0.42f, 0.42f, 1.0f);
                    case LogSeverity::Warning:    return ImVec4(1.0f, 0.80f, 0.30f, 1.0f);
                    case LogSeverity::ReplInput:  return ImVec4(0.45f, 0.85f, 1.0f, 1.0f);
                    case LogSeverity::ReplOutput: return ImVec4(0.55f, 0.92f, 0.62f, 1.0f);
                    case LogSeverity::Divider:    return ImVec4(0.59f, 0.83f, 1.0f, 1.0f);
                    case LogSeverity::Info:
                    default:                      return ImVec4(0.86f, 0.88f, 0.90f, 1.0f);
                }
            };

            auto drawDividerBanner = [](ImDrawList* dl, float bandX0, float bandX1, float rowY0, float rowY1,
                                        const LogEntry& e, bool isSelected, bool isHovered) {
                char label[160];
                std::snprintf(label, sizeof(label), "%s  [%s]", e.text.c_str(), e.timestamp.c_str());
                const ImVec2 labelSz = ImGui::CalcTextSize(label);
                const float midY = 0.5f * (rowY0 + rowY1);
                const float bandW = bandX1 - bandX0;
                const float labelX = (bandW > labelSz.x + 12.0f)
                                         ? (bandX0 + 0.5f * (bandW - labelSz.x))
                                         : (bandX0 + 6.0f);
                const float labelY = midY - 0.5f * labelSz.y;

                const ImU32 bgCol = isSelected
                                        ? IM_COL32(55, 110, 185, 122)
                                        : (isHovered ? IM_COL32(62, 118, 184, 68) : IM_COL32(52, 98, 154, 42));
                const ImU32 ruleCol = isSelected
                                          ? IM_COL32(145, 205, 255, 205)
                                          : IM_COL32(105, 175, 230, 145);
                const ImU32 textCol = IM_COL32(160, 218, 255, 255);

                dl->AddRectFilled(ImVec2(bandX0, rowY0 - 1.0f), ImVec2(bandX1, rowY1 + 1.0f), bgCol, 2.0f);
                const float leftRuleEnd = labelX - 10.0f;
                const float rightRuleStart = labelX + labelSz.x + 10.0f;
                if (leftRuleEnd > bandX0 + 12.0f) {
                    dl->AddLine(ImVec2(bandX0 + 8.0f, midY), ImVec2(leftRuleEnd, midY), ruleCol, 1.5f);
                }
                if (bandX1 - 8.0f > rightRuleStart + 4.0f) {
                    dl->AddLine(ImVec2(rightRuleStart, midY), ImVec2(bandX1 - 8.0f, midY), ruleCol, 1.5f);
                }
                dl->AddText(ImVec2(labelX, labelY), textCol, label);
            };

            auto handleRowSelection = [&](int row, const LogEntry& e, bool doubleClicked) {
                if (doubleClicked) {
                    if (e.severity == LogSeverity::ReplInput) {
                        const std::string cleanCmd = StripReplPromptPrefix(e.text);
                        ImGui::SetClipboardText(cleanCmd.c_str());
                        mCopiedToastTimer = 1.5f;
                        // Also recall straight into the lua> prompt (great on Wayland/VR without clipboard!)
                        if (!mMultilineRepl && cleanCmd.find('\n') != std::string::npos) {
                            mMultilineRepl = true;
                        }
                        std::string recallText = mMultilineRepl ? cleanCmd : CollapseNewlinesToSpaces(cleanCmd);
                        recallText.erase(std::remove(recallText.begin(), recallText.end(), '\r'), recallText.end());
                        std::snprintf(mReplBuf, sizeof(mReplBuf), "%s", recallText.c_str());
                        mHistoryPos = -1;
                        mHistoryPopupOpen = false;
                        CloseAutocomplete(true);
                        mAcLastText = recallText;
                        mAcLastCursor = 0;
                        if (!IsInVR()) {
                            mRefocusRepl = true;
                            mPendingCursorMove = 1;
                        }
                        mSelStart = mSelEnd = mSelAnchor = row;
                        return;
                    }
                    std::string clipText = (e.severity == LogSeverity::Divider)
                                               ? ("--- " + e.text + " [" + e.timestamp + "] ---")
                                               : EntryPlainText(e);
                    ImGui::SetClipboardText(clipText.c_str());
                    mCopiedToastTimer = 1.5f;
                    mSelStart = mSelEnd = mSelAnchor = row;
                    return;
                }
                const bool shift = ImGui::GetIO().KeyShift;
                if (shift && mSelAnchor >= 0) {
                    mSelStart = std::min(mSelAnchor, row);
                    mSelEnd = std::max(mSelAnchor, row);
                } else if (mSelStart == row && mSelEnd == row) {
                    mSelStart = mSelEnd = mSelAnchor = -1;
                } else {
                    mSelStart = mSelEnd = mSelAnchor = row;
                }
            };

            // Keyboard selection navigation ONLY when log viewport (not lua> prompt) has focus
            if (ImGui::IsWindowFocused(ImGuiFocusedFlags_ChildWindows) && filteredCount > 0) {
                const ImGuiIO& io = ImGui::GetIO();
                if (ImGui::IsKeyPressed(ImGuiKey_Escape)) {
                    mSelStart = mSelEnd = mSelAnchor = -1;
                } else if (ImGui::IsKeyPressed(ImGuiKey_UpArrow)) {
                    int next = (mSelStart < 0) ? (filteredCount - 1) : std::max(0, mSelEnd - 1);
                    if (io.KeyShift && mSelAnchor >= 0) {
                        int cur = (mSelEnd == mSelAnchor) ? std::max(0, mSelStart - 1) : std::max(0, mSelEnd - 1);
                        mSelStart = std::min(mSelAnchor, cur);
                        mSelEnd = std::max(mSelAnchor, cur);
                    } else {
                        mSelStart = mSelEnd = mSelAnchor = next;
                    }
                } else if (ImGui::IsKeyPressed(ImGuiKey_DownArrow)) {
                    int next = (mSelStart < 0) ? 0 : std::min(filteredCount - 1, mSelEnd + 1);
                    if (io.KeyShift && mSelAnchor >= 0) {
                        int cur = std::min(filteredCount - 1, mSelEnd + 1);
                        mSelStart = std::min(mSelAnchor, cur);
                        mSelEnd = std::max(mSelAnchor, cur);
                    } else {
                        mSelStart = mSelEnd = mSelAnchor = next;
                    }
                } else if ((io.KeyCtrl || io.KeySuper) && ImGui::IsKeyPressed(ImGuiKey_C) && mSelStart >= 0 && mSelEnd >= mSelStart) {
                    bool pureReplSelection = !mCopyTimestamps;
                    if (pureReplSelection) {
                        for (int idx = mSelStart; idx <= mSelEnd && idx < filteredCount; ++idx) {
                            if (filtered[static_cast<size_t>(idx)].severity != LogSeverity::ReplInput) {
                                pureReplSelection = false;
                                break;
                            }
                        }
                    }
                    std::ostringstream oss;
                    for (int idx = mSelStart; idx <= mSelEnd && idx < filteredCount; ++idx) {
                        const auto& e = filtered[static_cast<size_t>(idx)];
                        if (e.severity == LogSeverity::Divider) {
                            if (mCopyTimestamps) {
                                oss << "--- " << e.text << " [" << e.timestamp << "] ---";
                            } else {
                                oss << "--- " << e.text << " ---";
                            }
                        } else {
                            if (mCopyTimestamps) {
                                oss << "[" << e.timestamp << "] ";
                            }
                            if (pureReplSelection && e.severity == LogSeverity::ReplInput) {
                                oss << StripReplPromptPrefix(e.text);
                            } else {
                                oss << EntryPlainText(e);
                            }
                        }
                        if (mSelStart != mSelEnd) {
                            oss << "\n";
                        }
                    }
                    ImGui::SetClipboardText(oss.str().c_str());
                    mCopiedToastTimer = 1.5f;
                }
            }

            const bool pureReplSelection = [&]() {
                if (mSelStart < 0 || mSelEnd < mSelStart || mCopyTimestamps) return false;
                for (int idx = mSelStart; idx <= mSelEnd && idx < filteredCount; ++idx) {
                    if (filtered[static_cast<size_t>(idx)].severity != LogSeverity::ReplInput) {
                        return false;
                    }
                }
                return true;
            }();

            if (filtered.empty()) {
                ImGui::TextDisabled("(No matching log entries -- type :help in the Lua prompt below to get started)");
            } else if (mWrapLines) {
                // 2-column borderless table gives pixel-perfect hanging indent + full-row selection highlight
                ImDrawList* dl = ImGui::GetWindowDrawList();
                const ImVec2 logClipMin = dl->GetClipRectMin();
                const ImVec2 logClipMax = dl->GetClipRectMax();
                const float winLeft = ImGui::GetWindowPos().x;
                const float winRight = winLeft + ImGui::GetWindowWidth();
                const float lineH = ImGui::GetTextLineHeight();
                const bool logHovered = ImGui::IsWindowHovered(ImGuiHoveredFlags_ChildWindows);
                if (ImGui::BeginTable("##DevConWrapTbl", 2, ImGuiTableFlags_SizingFixedFit | ImGuiTableFlags_NoPadOuterX)) {
                    ImGui::TableSetupColumn("Time", ImGuiTableColumnFlags_WidthFixed);
                    ImGui::TableSetupColumn("Msg", ImGuiTableColumnFlags_WidthStretch);
                    for (int row = 0; row < filteredCount; ++row) {
                        const LogEntry& e = filtered[static_cast<size_t>(row)];
                        const bool isSelected = (mSelStart >= 0 && row >= mSelStart && row <= mSelEnd);
                        ImGui::TableNextRow();

                        if (e.severity == LogSeverity::Divider) {
                            ImGui::TableSetColumnIndex(0);
                            const float rowY0 = ImGui::GetCursorScreenPos().y;
                            ImGui::Dummy(ImVec2(0.0f, lineH));

                            ImGui::TableSetColumnIndex(1);
                            ImGui::PushID(row);
                            ImGui::Dummy(ImVec2(ImGui::GetContentRegionAvail().x, lineH));
                            const float rowY1 = rowY0 + lineH;
                            const bool rowHovered = logHovered &&
                                                    ImGui::IsMouseHoveringRect(ImVec2(winLeft, rowY0), ImVec2(winRight, rowY1));
                            dl->PushClipRect(logClipMin, logClipMax, false);
                            drawDividerBanner(dl, logClipMin.x + 2.0f, logClipMax.x - 2.0f, rowY0, rowY1,
                                              e, isSelected, rowHovered);
                            dl->PopClipRect();
                            if (rowHovered) {
                                ImGui::SetMouseCursor(ImGuiMouseCursor_Hand);
                                if (ImGui::IsMouseDoubleClicked(ImGuiMouseButton_Left)) {
                                    handleRowSelection(row, e, true);
                                } else if (ImGui::IsMouseClicked(ImGuiMouseButton_Left)) {
                                    handleRowSelection(row, e, false);
                                }
                            }
                            ImGui::PopID();
                            continue;
                        }

                        ImGui::TableSetColumnIndex(0);
                        const float rowY0 = ImGui::GetCursorScreenPos().y;
                        ImGui::TextDisabled("[%s]", e.timestamp.c_str());

                        ImGui::TableSetColumnIndex(1);
                        ImGui::PushID(row);
                        const bool stripPromptVisual =
                            isSelected && pureReplSelection &&
                            e.severity == LogSeverity::ReplInput &&
                            e.text.rfind("> ", 0) == 0;
                        if (stripPromptVisual) {
                            ImGui::PushStyleColor(ImGuiCol_Text, colorForSeverity(e.severity));
                            ImGui::TextUnformatted("> ");
                            ImGui::SameLine(0.0f, 0.0f);
                            const ImVec2 codePos = ImGui::GetCursorScreenPos();
                            const float wrapW = std::max(20.0f, ImGui::GetContentRegionAvail().x);
                            const char* codeStr = e.text.c_str() + 2;
                            const ImVec2 codeSz = ImGui::CalcTextSize(codeStr, nullptr, false, wrapW);
                            dl->AddRectFilled(
                                ImVec2(codePos.x - 1.0f, codePos.y),
                                ImVec2(winRight, codePos.y + std::max(lineH, codeSz.y)),
                                IM_COL32(55, 110, 185, 115));
                            ImGui::BeginGroup();
                            ImGui::PushTextWrapPos(ImGui::GetCursorPosX() + wrapW);
                            ImGui::TextUnformatted(codeStr);
                            ImGui::PopTextWrapPos();
                            ImGui::EndGroup();
                            ImGui::PopStyleColor();
                        } else {
                            ImGui::PushStyleColor(ImGuiCol_Text, colorForSeverity(e.severity));
                            if (e.styled) {
                                ImGui::BeginGroup();
                                ImGui::StyledTextWrappedUnformatted(e.text.c_str());
                                ImGui::EndGroup();
                            } else {
                                ImGui::TextWrapped("%s", e.text.c_str());
                            }
                            ImGui::PopStyleColor();
                        }
                        const float rowY1 = ImGui::GetItemRectMax().y;
                        const bool rowHovered = logHovered &&
                                                ImGui::IsMouseHoveringRect(ImVec2(winLeft, rowY0), ImVec2(winRight, rowY1));
                        if (isSelected) {
                            if (!stripPromptVisual) {
                                // Visually match what gets copied: full row when Copy Timestamps is ON, message column only when OFF
                                ImGui::TableSetBgColor(
                                    mCopyTimestamps ? ImGuiTableBgTarget_RowBg1 : ImGuiTableBgTarget_CellBg,
                                    IM_COL32(55, 110, 185, 115));
                            }
                        } else if (rowHovered) {
                            ImGui::TableSetBgColor(ImGuiTableBgTarget_RowBg1, IM_COL32(255, 255, 255, 22));
                        }
                        if (rowHovered) {
                            ImGui::SetMouseCursor(ImGuiMouseCursor_Hand);
                            if (ImGui::IsMouseDoubleClicked(ImGuiMouseButton_Left)) {
                                handleRowSelection(row, e, true);
                            } else if (ImGui::IsMouseClicked(ImGuiMouseButton_Left)) {
                                handleRowSelection(row, e, false);
                            }
                        }
                        ImGui::PopID();
                    }
                    ImGui::EndTable();
                }
            } else {
                // Match the exact same crisp blue selection & timestamp-inclusion visual as Wrap ON mode
                ImGui::PushStyleColor(ImGuiCol_Header, ImVec4(0.22f, 0.43f, 0.73f, 0.48f));
                ImGui::PushStyleColor(ImGuiCol_HeaderActive, ImVec4(0.22f, 0.43f, 0.73f, 0.65f));
                ImDrawList* dl = ImGui::GetWindowDrawList();
                const ImVec2 logClipMin = dl->GetClipRectMin();
                const ImVec2 logClipMax = dl->GetClipRectMax();
                const float lineH = ImGui::GetTextLineHeight();
                ImGuiListClipper clipper;
                clipper.Begin(filteredCount);
                while (clipper.Step()) {
                    for (int row = clipper.DisplayStart; row < clipper.DisplayEnd; ++row) {
                        const LogEntry& e = filtered[static_cast<size_t>(row)];
                        const bool isSelected = (mSelStart >= 0 && row >= mSelStart && row <= mSelEnd);
                        ImGui::PushID(row);
                        if (e.severity == LogSeverity::Divider) {
                            const float rowY0 = ImGui::GetCursorScreenPos().y;
                            const float rowY1 = rowY0 + lineH;
                            // Exact lineH height keeps ImGuiListClipper calculations 100% uniform
                            ImGui::PushStyleColor(ImGuiCol_Header, ImVec4(0, 0, 0, 0));
                            ImGui::PushStyleColor(ImGuiCol_HeaderHovered, ImVec4(0, 0, 0, 0));
                            ImGui::PushStyleColor(ImGuiCol_HeaderActive, ImVec4(0, 0, 0, 0));
                            if (ImGui::Selectable("##DevConDivider", isSelected,
                                                  ImGuiSelectableFlags_AllowDoubleClick | ImGuiSelectableFlags_SpanAllColumns,
                                                  ImVec2(0.0f, lineH))) {
                                handleRowSelection(row, e, ImGui::IsMouseDoubleClicked(ImGuiMouseButton_Left));
                            }
                            ImGui::PopStyleColor(3);
                            const bool rowHovered = ImGui::IsItemHovered();
                            drawDividerBanner(dl, logClipMin.x + 2.0f, logClipMax.x - 2.0f, rowY0, rowY1,
                                              e, isSelected, rowHovered);
                            if (rowHovered) {
                                ImGui::SetMouseCursor(ImGuiMouseCursor_Hand);
                            }
                            ImGui::PopID();
                            continue;
                        }
                        const ImVec2 tsPos = ImGui::GetCursorScreenPos();
                        char tsBuf[24];
                        std::snprintf(tsBuf, sizeof(tsBuf), "[%s]", e.timestamp.c_str());
                        const ImVec2 tsSz = ImGui::CalcTextSize(tsBuf);
                        if (isSelected && mCopyTimestamps) {
                            // Extend the blue selection highlight seamlessly across the timestamp prefix
                            dl->AddRectFilled(
                                ImVec2(tsPos.x - 2.0f, tsPos.y),
                                ImVec2(tsPos.x + tsSz.x + 6.0f, tsPos.y + tsSz.y),
                                IM_COL32(56, 110, 186, 122));
                        }
                        ImGui::TextDisabled("%s", tsBuf);
                        ImGui::SameLine(0.0f, 6.0f);
                        const bool stripPromptVisual =
                            isSelected && pureReplSelection &&
                            e.severity == LogSeverity::ReplInput &&
                            e.text.rfind("> ", 0) == 0;
                        const char* selLabel = e.text.c_str();
                        if (stripPromptVisual) {
                            ImGui::PushStyleColor(ImGuiCol_Text, colorForSeverity(e.severity));
                            ImGui::TextUnformatted("> ");
                            ImGui::PopStyleColor();
                            if (ImGui::IsItemHovered()) {
                                ImGui::SetMouseCursor(ImGuiMouseCursor_Hand);
                                if (ImGui::IsMouseDoubleClicked(ImGuiMouseButton_Left)) {
                                    handleRowSelection(row, e, true);
                                } else if (ImGui::IsMouseClicked(ImGuiMouseButton_Left)) {
                                    handleRowSelection(row, e, false);
                                }
                            }
                            ImGui::SameLine(0.0f, 0.0f);
                            selLabel = e.text.c_str() + 2;
                        }
                        ImGui::PushStyleColor(
                            ImGuiCol_HeaderHovered,
                            isSelected ? ImVec4(0.26f, 0.49f, 0.80f, 0.58f) : ImVec4(1.0f, 1.0f, 1.0f, 0.09f));
                        ImGui::PushStyleColor(ImGuiCol_Text, colorForSeverity(e.severity));
                        if (e.styled && !stripPromptVisual) {
                            const ImVec2 rowStart = ImGui::GetCursorScreenPos();
                            if (ImGui::Selectable("##DevConStyledRow", isSelected,
                                                  ImGuiSelectableFlags_AllowDoubleClick, ImVec2(0.0f, lineH))) {
                                handleRowSelection(row, e, ImGui::IsMouseDoubleClicked(ImGuiMouseButton_Left));
                            }
                            const bool styledHovered = ImGui::IsItemHovered();
                            const ImVec2 afterRow = ImGui::GetCursorScreenPos();
                            ImGui::SetCursorScreenPos(rowStart);
                            ImGui::StyledTextUnformatted(e.text.c_str());
                            // Restore exact clipper row cadence and clear ImGui's DC.IsSetPos flag
                            // so ImGui v1.92+ ErrorCheckUsingSetCursorPosToExtendParentBoundaries()
                            // never fires when a styled row is the last visible line in the log.
                            ImGui::SetCursorScreenPos(ImVec2(afterRow.x, afterRow.y - ImGui::GetStyle().ItemSpacing.y));
                            ImGui::Dummy(ImVec2(0.0f, 0.0f));
                            ImGui::PopStyleColor(2);
                            if (styledHovered) {
                                ImGui::SetMouseCursor(ImGuiMouseCursor_Hand);
                            }
                        } else {
                            if (ImGui::Selectable(selLabel, isSelected, ImGuiSelectableFlags_AllowDoubleClick)) {
                                handleRowSelection(row, e, ImGui::IsMouseDoubleClicked(ImGuiMouseButton_Left));
                            }
                            ImGui::PopStyleColor(2);
                            if (ImGui::IsItemHovered()) {
                                ImGui::SetMouseCursor(ImGuiMouseCursor_Hand);
                            }
                        }
                        ImGui::PopID();
                    }
                }
                ImGui::PopStyleColor(2);
            }

            if (mAutoScroll && (logChanged || ImGui::GetScrollY() >= ImGui::GetScrollMaxY() - 8.0f)) {
                ImGui::SetScrollHereY(1.0f);
            }

            if (logFont) {
                ImGui::PopFont();
            }
            ImGui::SetWindowFontScale(1.0f);
        }
        ImGui::EndChild();

        // --------------------------------------------------------------------
        // BOTTOM DOCKED PROTECTED LUA PROMPT (1-Line or Zip-Open Multiline)
        // --------------------------------------------------------------------
        ImGui::Separator();

        if (mCopiedToastTimer > 0.0f) {
            mCopiedToastTimer -= ImGui::GetIO().DeltaTime;
        }

        const bool inVR = IsInVR();
        auto pasteFromClipboard = [&]() {
            const char* clip = ImGui::GetClipboardText();
            if (!clip || clip[0] == '\0') {
                return;
            }
            std::string pasted(clip);
            pasted.erase(std::remove(pasted.begin(), pasted.end(), '\r'), pasted.end());
            while (!pasted.empty() && pasted.back() == '\n') {
                pasted.pop_back();
            }
            if (pasted.empty()) {
                return;
            }
            if (pasted.size() >= sizeof(mReplBuf)) {
                devcon::AppendConsoleMessage(
                    "Clipboard text exceeded the 64 KB console prompt buffer and was truncated (save larger scripts to a .lua file and use Run File).",
                    devcon::ConsolePrintLevel::Warning, false);
            }
            std::snprintf(mReplBuf, sizeof(mReplBuf), "%s", pasted.c_str());
            if (pasted.find('\n') != std::string::npos) {
                mMultilineRepl = true;
            }
            mAcLastText = mReplBuf;
            mAcLastCursor = static_cast<int>(std::strlen(mReplBuf));
            mHistoryPos = -1;
            mHistoryPopupOpen = false;
            CloseAutocomplete(true);
            ImGui::ClearActiveID();
            if (!inVR) {
                mRefocusRepl = true;
                mPendingCursorMove = 2;
            }
        };

        const float promptBtnH = ImGui::GetFrameHeight();
        auto drawPasteBtn = [&]() {
            if (smallFont) ImGui::PushFont(smallFont);
            if (ImGui::ButtonLink("Paste##DevConPasteBtn", ImVec2(0.0f, mMultilineRepl ? 0.0f : promptBtnH))) {
                pasteFromClipboard();
            }
            if (smallFont) ImGui::PopFont();
            ImGui::TimedTooltip::TextMD(
                "**Paste from Clipboard**\n\n"
                "Pastes clipboard text into the prompt (automatically expands **Multi** for multiline snippets -- "
                "ideal in VR for running **Copy**'d manual examples without opening the VR keyboard).");
        };

        if (mMultilineRepl) {
            // Stack "lua>" with a compact [Paste] button directly underneath in the left gutter.
            ImGui::BeginGroup();
            ImGui::AlignTextToFramePadding();
            if (flywithlua::LuaIsRunning) {
                ImGui::TextColored(ImVec4(0.45f, 0.85f, 1.0f, 1.0f), "lua>");
            } else {
                ImGui::TextDisabled("halted>");
            }
            ImGui::SetCursorPosY(ImGui::GetCursorPosY() + 2.0f);
            drawPasteBtn();
            ImGui::EndGroup();
            ImGui::SameLine();
        } else {
            ImGui::AlignTextToFramePadding();
            if (flywithlua::LuaIsRunning) {
                ImGui::TextColored(ImVec4(0.45f, 0.85f, 1.0f, 1.0f), "lua>");
            } else {
                ImGui::TextDisabled("halted>");
            }
            if (inVR) {
                ImGui::SameLine(0.0f, 6.0f);
                drawPasteBtn();
            }
            ImGui::SameLine();
        }
        const bool showHistArrows = inVR || mMultilineRepl;
        const bool stackPromptCluster = mMultilineRepl;
        const bool showRunBtn = mMultilineRepl || inVR;
        const float spacing = ImGui::GetStyle().ItemSpacing.x;
        const float clusterGap = 2.0f;
        const float clearReplW = 22.0f;
        const float histBtnW = 22.0f;
        const float promptClusterW = stackPromptCluster
                                         ? (clusterGap + clearReplW)
                                         : (clusterGap + clearReplW + (showHistArrows ? (2.0f * (clusterGap + histBtnW)) : 0.0f));
        const float actionSlotW = mMultilineRepl ? 0.0f : (showRunBtn ? 68.0f : (promptBtnH - 2.0f));
        // Associate [x] (+ VR [Up]/[Down] or borderless (i)) tightly with the input box and give generous
        // breathing room (16px right gap) before the Multi toggle in 2D 1-line mode.
        const float gapBeforeAction = mMultilineRepl ? spacing : (showRunBtn ? spacing : 4.0f);
        const float gapAfterAction = mMultilineRepl ? 0.0f : (showRunBtn ? spacing : 16.0f);
        const float fontSzBody = ImGui::GetFontSize();
        const float togScaleBody = (ImGui::ToggleButtonDetail::GetToggleConfig().scale > 0.0f)
                                       ? ImGui::ToggleButtonDetail::GetToggleConfig().scale
                                       : 0.78f;
        const float multiPillH = std::floor(fontSzBody * togScaleBody + 0.5f);
        const float multiPillW = std::floor(multiPillH * 1.90f + 0.5f);
        const float multiToggleW = multiPillW + ImGui::GetStyle().ItemInnerSpacing.x + ImGui::CalcTextSize("Multi").x;
        const float helpBtnWidth = 54.0f;
        const float rightStackW = multiToggleW + spacing + helpBtnWidth;
        const float inputWidth = std::max(
            140.0f,
            ImGui::GetContentRegionAvail().x - promptClusterW - gapBeforeAction - actionSlotW - gapAfterAction - rightStackW);

        bool submitted = false;
        bool replActive = false;
        bool replHovered = false;
        bool historyNavTriggered = false;
        ImVec2 replRectMin(0.0f, 0.0f);
        ImVec2 replRectMax(0.0f, 0.0f);
        if (replFont) {
            ImGui::PushFont(replFont);
        }
        ImGui::PushStyleColor(ImGuiCol_Border, ImVec4(0.60f, 0.66f, 0.76f, 0.85f));
        ImGui::PushStyleColor(ImGuiCol_FrameBg, ImVec4(0.14f, 0.17f, 0.22f, 0.94f));
        if (!mMultilineRepl && mReplBuf[0] == '\0' && mReplItemId != 0 && ImGui::GetActiveID() == mReplItemId) {
            const ImGuiIO& io = ImGui::GetIO();
            if ((io.KeyCtrl || io.KeySuper) && ImGui::IsKeyPressed(ImGuiKey_V, false)) {
                if (const char* clip = ImGui::GetClipboardText()) {
                    if (std::strchr(clip, '\n') != nullptr) {
                        std::string pasted(clip);
                        pasted.erase(std::remove(pasted.begin(), pasted.end(), '\r'), pasted.end());
                        if (pasted.size() >= sizeof(mReplBuf)) {
                devcon::AppendConsoleMessage(
                    "Clipboard text exceeded the 64 KB console prompt buffer and was truncated (save larger scripts to a .lua file and use Run File).",
                    devcon::ConsolePrintLevel::Warning, false);
            }
            std::snprintf(mReplBuf, sizeof(mReplBuf), "%s", pasted.c_str());
                        mMultilineRepl = true;
                        mAcLastText = mReplBuf;
                        mAcLastCursor = static_cast<int>(std::strlen(mReplBuf));
                        mHistoryPos = -1;
                        mHistoryPopupOpen = false;
                        CloseAutocomplete(true);
                        ImGui::ClearActiveID();
                        if (!inVR) {
                            mRefocusRepl = true;
                            mPendingCursorMove = 2;
                        }
                    }
                }
            }
        }
        if (mRefocusRepl) {
            if (!inVR) {
                ImGui::SetKeyboardFocusHere();
            }
            mRefocusRepl = false;
        }
        if (mMultilineRepl) {
            const ImGuiInputTextFlags multiFlags =
                ImGuiInputTextFlags_EnterReturnsTrue |
                ImGuiInputTextFlags_CallbackAlways |
                ImGuiInputTextFlags_CallbackCompletion;
            submitted = ImGui::InputTextMultiline(
                "##DevConReplMulti",
                mReplBuf,
                sizeof(mReplBuf),
                ImVec2(inputWidth, replBoxH),
                multiFlags,
                &FWLDevConsoleWindow::ReplHistoryCallbackStub,
                this);
            mReplItemId = ImGui::GetItemID();
            replRectMin = ImGui::GetItemRectMin();
            replRectMax = ImGui::GetItemRectMax();
            mLastReplRectMin = replRectMin;
            mLastReplRectMax = replRectMax;
            replActive = ImGui::IsItemActive();
            replHovered = ImGui::IsItemHovered(ImGuiHoveredFlags_AllowWhenBlockedByActiveItem);
            if (replActive) {
                const ImGuiIO& io = ImGui::GetIO();
                if (io.KeyAlt && !mHistory.empty()) {
                    if (ImGui::IsKeyPressed(ImGuiKey_UpArrow)) {
                        mPendingHistoryDelta -= 1;
                        historyNavTriggered = true;
                    } else if (ImGui::IsKeyPressed(ImGuiKey_DownArrow)) {
                        mPendingHistoryDelta += 1;
                        historyNavTriggered = true;
                    }
                }
            }
            // Allow mouse-wheel history stepping in Multi mode whenever no vertical scrollbar is needed
            // (<= 6 lines) OR while the History popup is already open (so rolling past a tall entry won't trap the wheel).
            if ((replLineCount <= 6 || mHistoryPopupOpen) && !mHistory.empty()) {
                const float wheel = mVrWheelLatch.EndItem(inVR, replRectMin, replRectMax, replHovered, true);
                if (std::fabs(wheel) > 0.001f) {
                    const int delta = (wheel > 0.0f) ? -1 : 1;
                    historyNavTriggered = true;
                    if (replActive) {
                        mPendingHistoryDelta += delta;
                    } else {
                        StepHistory(delta, false);
                    }
                }
            } else {
                mVrWheelLatch.Reset();
            }
        } else {
            ImGui::SetNextItemWidth(inputWidth);
            submitted = ImGui::InputText(
                "##DevConReplInput",
                mReplBuf,
                sizeof(mReplBuf),
                ImGuiInputTextFlags_EnterReturnsTrue | ImGuiInputTextFlags_CallbackHistory | ImGuiInputTextFlags_CallbackCompletion | ImGuiInputTextFlags_CallbackAlways,
                &FWLDevConsoleWindow::ReplHistoryCallbackStub,
                this);
            mReplItemId = ImGui::GetItemID();
            replRectMin = ImGui::GetItemRectMin();
            replRectMax = ImGui::GetItemRectMax();
            mLastReplRectMin = replRectMin;
            mLastReplRectMax = replRectMax;
            replActive = ImGui::IsItemActive();
            replHovered = ImGui::IsItemHovered(ImGuiHoveredFlags_AllowWhenBlockedByActiveItem);

            // Mouse-wheel / VR thumbstick history stepping ("thumbstickin' roll-up")
            // with forgiving VR capture halo so wrist drift never slips off onto the log above.
            const float wheel = mVrWheelLatch.EndItem(
                inVR,
                replRectMin,
                replRectMax,
                ImGui::IsItemHovered(),
                !mHistory.empty());
            if (std::fabs(wheel) > 0.001f) {
                // Wheel UP (> 0) -> older history (same as Up arrow); wheel DOWN (< 0) -> newer / empty
                const int delta = (wheel > 0.0f) ? -1 : 1;
                historyNavTriggered = true;
                if (replActive) {
                    mPendingHistoryDelta += delta;
                } else {
                    StepHistory(delta, false);
                }
            }
        }
        ImGui::PopStyleColor(2);
        if (replFont) {
            ImGui::PopFont();
        }

        // Handle Esc dismissal & Enter acceptance when user explicitly navigated suggestions
        if (ImGui::IsKeyPressed(ImGuiKey_Escape)) {
            if (mAcOpen) {
                CloseAutocomplete(true);
            } else if (mHistoryPopupOpen) {
                mHistoryPopupOpen = false;
            }
        }
        if (submitted && mAcOpen && mAcUserNavigated && !mAcCandidates.empty()) {
            const int selIdx = std::max(0, std::min(mAcSelected, static_cast<int>(mAcCandidates.size()) - 1));
            QueueAcAcceptance(mAcCandidates[static_cast<size_t>(selIdx)]);
            submitted = false;
            if (!inVR) {
                mRefocusRepl = true;
            }
        }

        // Draw crisp 2-line hint with matching mini 3D keycaps inside empty Multi box
        if (mMultilineRepl && mReplBuf[0] == '\0' && replRectMax.x > replRectMin.x) {
            ImFont* hf = replFont ? replFont : monoFont;
            if (hf) ImGui::PushFont(hf);
            const float hfSize = 14.0f;
            const ImGuiStyle& st = ImGui::GetStyle();
            const ImVec2 clipMin(replRectMin.x + st.FramePadding.x, replRectMin.y + st.FramePadding.y);
            const ImVec2 clipMax(replRectMax.x - st.FramePadding.x, replRectMax.y - st.FramePadding.y);
            ImDrawList* dl = ImGui::GetWindowDrawList();
            const ImU32 hintCol = IM_COL32(172, 184, 202, 178);
            const float capFontSz = 12.0f;
            const float capH = 16.0f;
            const float capPadX = 4.0f;
            const float capBevel = 1.0f;

            auto drawTextRun = [&](float& x, float lineY, const char* txt) {
                dl->AddText(ImGui::GetFont(), hfSize, ImVec2(x, lineY), hintCol, txt);
                x += ImGui::GetFont()->CalcTextSizeA(hfSize, FLT_MAX, 0.0f, txt).x;
            };
            auto drawKeycap = [&](float& x, float lineY, const char* label) {
                const ImVec2 lsz = ImGui::GetFont()->CalcTextSizeA(capFontSz, FLT_MAX, 0.0f, label);
                const float kw = std::floor(lsz.x + capPadX * 2.0f + 0.5f);
                const float kx = std::floor(x + 2.0f + 0.5f);
                const float ky = std::floor(lineY + (hfSize - capH) * 0.5f + 0.5f);
                const ImVec2 kMin(kx, ky);
                const ImVec2 kMax(kx + kw, ky + capH);
                dl->AddRectFilled(ImVec2(kMin.x, kMin.y + capBevel), kMax, IM_COL32(16, 18, 24, 170), 3.0f);
                dl->AddRectFilled(kMin, ImVec2(kMax.x, kMax.y - capBevel), IM_COL32(46, 51, 62, 182), 3.0f);
                dl->AddRect(kMin, ImVec2(kMax.x, kMax.y - capBevel), IM_COL32(124, 136, 156, 160), 3.0f, 0, 1.0f);
                const float ty = std::floor(kMin.y + ((capH - capBevel) - capFontSz) * 0.5f + 0.5f);
                dl->AddText(ImGui::GetFont(), capFontSz, ImVec2(kMin.x + capPadX, ty), hintCol, label);
                x = kMax.x + 2.0f;
            };

            dl->PushClipRect(clipMin, clipMax, true);
            const float line1Y = std::floor(clipMin.y + 3.0f);
            float x1 = clipMin.x;
            drawTextRun(x1, line1Y, "Enter Lua here (");
            drawKeycap(x1, line1Y, "Enter");
            drawTextRun(x1, line1Y, " adds new line; arrows edit text)");

            const float line2Y = std::floor(line1Y + hfSize + 7.0f);
            float x2 = clipMin.x;
            drawTextRun(x2, line2Y, "Press ");
            drawKeycap(x2, line2Y, "Ctrl+Enter");
            drawTextRun(x2, line2Y, " or ");
            drawKeycap(x2, line2Y, "Run");
            drawTextRun(x2, line2Y, " to execute; ");
            drawKeycap(x2, line2Y, "Alt+Up/Dn");
            drawTextRun(x2, line2Y, " or wheel for history");

            dl->PopClipRect();
            if (hf) ImGui::PopFont();
        }

        // Draw crisp 1-step-smaller monospace hint + inline [Up] keycap when 1-line prompt is empty
        if (!mMultilineRepl && mReplBuf[0] == '\0' && replRectMax.x > replRectMin.x) {
            ImFont* hf = replFont ? replFont : monoFont;
            if (hf) ImGui::PushFont(hf);
            const float hfSize = 14.5f;
            const ImGuiStyle& st = ImGui::GetStyle();
            const ImVec2 clipMin(replRectMin.x + st.FramePadding.x, replRectMin.y + 1.0f);
            const ImVec2 clipMax(replRectMax.x - st.FramePadding.x, replRectMax.y - 1.0f);
            const float textY = std::floor(0.5f * (replRectMin.y + replRectMax.y - hfSize) + 0.5f);
            ImDrawList* dl = ImGui::GetWindowDrawList();
            const ImU32 hintCol = IM_COL32(172, 184, 202, 188);
            const char* part1 = "Run Lua, =expr, path/to/dr[i], or :help (";
            const char* part2 = " for history)";
            const ImVec2 p1Sz = ImGui::GetFont()->CalcTextSizeA(hfSize, FLT_MAX, 0.0f, part1);

            dl->PushClipRect(clipMin, clipMax, true);
            float curX = clipMin.x;
            dl->AddText(ImGui::GetFont(), hfSize, ImVec2(curX, textY), hintCol, part1);
            curX += p1Sz.x + 2.0f;

            // Compact ImGee-style 3D [arrow-up] keycap matching <kbd>↑</kbd> in the (i) tooltip.
            // Integer-snap kMin.x and use an odd width (19px) with an odd icon size (11px) so
            // the arrow shaft center (kMin.x + 9.5) sits dead-center between the 1px borders.
            const float iconSz = 11.0f;
            const float kPadX = 4.0f;
            const float kPadY = 2.5f;
            const float kBevel = 1.0f;
            const float kW = iconSz + kPadX * 2.0f; // 19.0f (odd)
            const float kH = std::floor(iconSz + kPadY * 2.0f + kBevel + 0.5f); // 17.0f
            const float kX = std::floor(curX + 0.5f);
            const float kY = std::floor(0.5f * (replRectMin.y + replRectMax.y - kH) + 0.5f);
            const ImVec2 kMin(kX, kY);
            const ImVec2 kMax(kX + kW, kY + kH);
            dl->AddRectFilled(ImVec2(kMin.x, kMin.y + kBevel), kMax, IM_COL32(16, 18, 24, 175), 3.0f);
            dl->AddRectFilled(kMin, ImVec2(kMax.x, kMax.y - kBevel), IM_COL32(46, 51, 62, 185), 3.0f);
            dl->AddRect(kMin, ImVec2(kMax.x, kMax.y - kBevel), IM_COL32(124, 136, 156, 165), 3.0f, 1.0f, ImDrawFlags_None);
            const float iconX = kMin.x + kPadX;
            const float iconY = kMin.y + 0.5f * ((kH - kBevel) - iconSz);
            ImGui::DrawVectorIcon(dl, ImVec2(iconX, iconY), iconSz, hintCol, "arrow-up");

            curX += kW + 2.0f;
            dl->AddText(ImGui::GetFont(), hfSize, ImVec2(curX, textY), hintCol, part2);
            dl->PopClipRect();
            if (hf) ImGui::PopFont();
        }

        // Inline prompt cluster immediately right of input box:
        // - In Multi mode: vertical 22px column [x] / [Up] / [Down] hugging the right edge (+48px wider box!).
        // - In 1-line mode: horizontal [x] (+ [Up] [Down] in VR only).
        ImGui::SameLine(0.0f, clusterGap);
        const bool hasReplText = (mReplBuf[0] != '\0' || mHistoryPos != -1);
        const float clusterBtnH = stackPromptCluster ? stackBtnH : promptBtnH;
        if (stackPromptCluster) {
            ImGui::BeginGroup();
            ImGui::PushStyleVar(ImGuiStyleVar_ItemSpacing, ImVec2(0.0f, stackGapY));
        }
        if (flywithlua::DrawClearFilterButton(
                "##ClearDevConRepl",
                hasReplText,
                clearReplW,
                clusterBtnH,
                "**Clear Prompt Input**\n\nClears the current input line and resets back to a fresh prompt (saved command history is preserved).",
                "**Clear Prompt Input**  <pill bg=#555B66 fg=#F0F2F5>EMPTY</pill>\n\nThe prompt is already empty.")) {
            mReplBuf[0] = '\0';
            mHistoryPos = -1;
            mHistoryPopupOpen = false;
            CloseAutocomplete(false);
            mAcLastText.clear();
            mAcLastCursor = 0;
            if (!inVR) {
                mRefocusRepl = true;
                mPendingCursorMove = 1;
            }
        }

        if (showHistArrows) {
            auto drawHistoryArrowBtn = [&](const char* id, const char* iconName, bool canStep, const char* activeTip, const char* idleTip) -> bool {
                const bool isDisabled = !canStep;
                bool clicked = false;
                if (isDisabled) {
                    ImGui::PushStyleVar(ImGuiStyleVar_Alpha, ImGui::GetStyle().Alpha * 0.42f);
                    ImGui::Button(id, ImVec2(histBtnW, clusterBtnH));
                    ImGui::PopStyleVar();
                } else {
                    clicked = ImGui::ButtonLink(id, ImVec2(histBtnW, clusterBtnH));
                }
                const ImVec2 bMin = ImGui::GetItemRectMin();
                const ImVec2 bMax = ImGui::GetItemRectMax();
                const bool hov = ImGui::IsItemHovered();
                if (hov && !mHistory.empty()) {
                    const float mw = ImGui::GetIO().MouseWheel;
                    if (std::fabs(mw) > 0.001f) {
                        StepHistory((mw > 0.0f) ? -1 : 1, !inVR);
                        historyNavTriggered = true;
                    }
                }
                ImDrawList* dl = ImGui::GetWindowDrawList();
                const float iconSz = std::max(9.0f, std::floor(std::min(histBtnW, clusterBtnH) * 0.50f));
                const float ix = std::floor(0.5f * (bMin.x + bMax.x - iconSz) + 0.5f);
                const float iy = std::floor(0.5f * (bMin.y + bMax.y - iconSz) + 0.5f);
                ImVec4 txtCol = ImGui::GetStyleColorVec4(ImGuiCol_Text);
                if (isDisabled) {
                    txtCol.w *= 0.45f;
                } else if (!hov) {
                    txtCol.w *= 0.88f;
                }
                ImGui::DrawVectorIcon(dl, ImVec2(ix, iy), iconSz, ImGui::ColorConvertFloat4ToU32(txtCol), iconName);
                ImGui::TimedTooltip::TextMD("%s", isDisabled ? idleTip : activeTip);
                return clicked;
            };

            if (!stackPromptCluster) {
                ImGui::SameLine(0.0f, clusterGap);
            }
            const bool canStepOlder = !mHistory.empty() && mHistoryPos != 0;
            if (drawHistoryArrowBtn(
                    "##DevConHistUp",
                    "arrow-up",
                    canStepOlder,
                    inVR
                        ? "**Previous Command** (<kbd>\xE2\x86\x91</kbd>)\n\nRecalls the previous command from persistent history without opening the VR keyboard."
                        : "**Previous Command** (<kbd>Alt+\xE2\x86\x91</kbd>)\n\nRecalls the previous command from persistent history (also via <kbd>Alt+\xE2\x86\x91</kbd> or mouse wheel).",
                    mHistory.empty()
                        ? "**Previous Command**  <pill bg=#555B66 fg=#F0F2F5>EMPTY</pill>\n\nNo saved commands in history yet."
                        : "**Previous Command**  <pill bg=#555B66 fg=#F0F2F5>OLDEST</pill>\n\nAlready at the oldest entry in command history.")) {
                StepHistory(-1);
                historyNavTriggered = true;
            }

            if (!stackPromptCluster) {
                ImGui::SameLine(0.0f, clusterGap);
            }
            const bool canStepNewer = (mHistoryPos != -1);
            if (drawHistoryArrowBtn(
                    "##DevConHistDown",
                    "arrow-down",
                    canStepNewer,
                    inVR
                        ? "**Next Command** (<kbd>\xE2\x86\x93</kbd>)\n\nSteps forward to a newer command in history (or returns to a fresh empty prompt)."
                        : "**Next Command** (<kbd>Alt+\xE2\x86\x93</kbd>)\n\nSteps forward to a newer command in history (also via <kbd>Alt+\xE2\x86\x93</kbd> or mouse wheel).",
                    "**Next Command**  <pill bg=#555B66 fg=#F0F2F5>NEWEST</pill>\n\nAlready at the newest prompt line.")) {
                StepHistory(+1);
                historyNavTriggered = true;
            }
        }
        if (stackPromptCluster) {
            ImGui::PopStyleVar();
            ImGui::EndGroup();
        }

        auto drawHorizontalRunButton = [&](float btnW, float btnH) {
            if (ImGui::ButtonLink("##DevConRunBtn", ImVec2(btnW, btnH))) {
                submitted = true;
            }
            const ImVec2 bMin = ImGui::GetItemRectMin();
            const ImVec2 bMax = ImGui::GetItemRectMax();
            const bool bHov = ImGui::IsItemHovered();
            {
                ImDrawList* dl = ImGui::GetWindowDrawList();
                const ImVec2 lblSz = ImGui::CalcTextSize("Run");
                const float arrowW = 12.0f;
                const float gap = 6.0f;
                const float startX = bMin.x + (bMax.x - bMin.x - (arrowW + gap + lblSz.x)) * 0.5f;
                const float cy = 0.5f * (bMin.y + bMax.y);
                const ImU32 col = bHov ? IM_COL32(255, 255, 255, 255) : IM_COL32(230, 236, 242, 235);
                const ImVec2 shaft[3] = {
                    ImVec2(startX + arrowW - 1.0f, cy - 4.0f),
                    ImVec2(startX + arrowW - 1.0f, cy + 2.0f),
                    ImVec2(startX + 1.5f, cy + 2.0f)
                };
                dl->AddPolyline(shaft, 3, col, 0, 1.5f);
                dl->AddTriangleFilled(
                    ImVec2(startX, cy + 2.0f),
                    ImVec2(startX + 4.0f, cy - 1.0f),
                    ImVec2(startX + 4.0f, cy + 5.0f),
                    col);
                dl->AddText(ImVec2(startX + arrowW + gap, bMin.y + (bMax.y - bMin.y - lblSz.y) * 0.5f), col, "Run");
            }
            ImGui::TimedTooltip::TextMD(
                "%s",
                mMultilineRepl
                    ? "**Run Multiline Lua Block** (<kbd>Ctrl+Enter</kbd>)\n\nExecutes safely via `lua_pcall` -- syntax or runtime errors print in red and **never** halt Lua or quarantine scripts."
                    : "**Run Lua Prompt** (<kbd>Enter</kbd>)\n\nExecutes the prompt line safely via `lua_pcall` without needing a keyboard -- syntax or runtime errors print in red and **never** halt Lua or quarantine scripts.");
        };

        auto drawMultiAndHelpRow = [&]() {
            if (ImGui::ToggleButton("Multi##ToggleMulti", &mMultilineRepl)) {
                flywithlua::scu::UpdatePrefInIniFile("DevConMultiline", mMultilineRepl ? "1" : "0");
                if (mMultilineRepl && mHistoryPos >= 0 && mHistoryPos < static_cast<int>(mHistory.size())) {
                    std::string raw = mHistory[static_cast<size_t>(mHistoryPos)];
                    raw.erase(std::remove(raw.begin(), raw.end(), '\r'), raw.end());
                    std::snprintf(mReplBuf, sizeof(mReplBuf), "%s", raw.c_str());
                    mAcLastText = mReplBuf;
                    mAcLastCursor = 0;
                }
                if (!inVR) {
                    mRefocusRepl = true;
                }
            }
            ImGui::TimedTooltip::TextMD(
                mMultilineRepl
                    ? "**Multiline Editor Mode**  <badge=success>ON</badge>\n\nAuto-growing Lua editor (<kbd>Enter</kbd> adds newlines; click **Run** or press <kbd>Ctrl+Enter</kbd> to execute; use the **\xE2\x86\x91** / **\xE2\x86\x93** buttons, <kbd>Alt+\xE2\x86\x91</kbd> / <kbd>Alt+\xE2\x86\x93</kbd>, or mouse wheel for history). Toggle OFF to return to 1-line mode."
                    : "**Multiline Editor Mode**  <pill bg=#555B66 fg=#F0F2F5>OFF</pill>\n\nSingle-line mode (<kbd>Enter</kbd> executes, <kbd>\xE2\x86\x91</kbd>/<kbd>\xE2\x86\x93</kbd> recalls history). Toggle ON to expand into a multiline Lua editor.");

            ImGui::SameLine();
            if (replFont) ImGui::PushFont(replFont);
            ImGui::PushStyleColor(ImGuiCol_Text, ImVec4(0.45f, 0.85f, 1.0f, 1.0f));
            if (ImGui::ButtonLink(":help##DevConHelpCmd", ImVec2(helpBtnWidth, promptBtnH))) {
                ExecuteReplCommand(":help");
            }
            ImGui::PopStyleColor();
            if (replFont) ImGui::PopFont();
            ImGui::TimedTooltip::TextMD(
                "**Run `:help`**\n\nInjects `:help` into the console above to list prompt shortcuts (`=expr`, `path/to/dr[i]`, `:manual`, `:reload`, `:qt`, `:clear`).");
        };

        ImGui::SameLine(0.0f, gapBeforeAction);
        if (mMultilineRepl) {
            // Multiline mode: stack [(*) Multi  :help] on Row 1 directly ABOVE a full-width [ ↵ Run ] button
            // on Rows 2-3 -- maximizes input box width while keeping Multi pinned in the exact same spot!
            ImGui::BeginGroup();
            drawMultiAndHelpRow();
            const float runRowH = std::max(promptBtnH, minMultiStackH - promptBtnH - 5.0f);
            ImGui::SetCursorPosY(ImGui::GetCursorPosY() + 1.0f);
            drawHorizontalRunButton(rightStackW, runRowH);
            ImGui::EndGroup();
        } else {
            if (showRunBtn) {
                drawHorizontalRunButton(actionSlotW, promptBtnH);
            } else {
                // Single-line 2D mode: clean borderless circular (i) icon hugging the input box
                const ImVec2 pMin = ImGui::GetCursorScreenPos();
                const ImVec2 pMax(pMin.x + actionSlotW, pMin.y + promptBtnH);
                ImGui::InvisibleButton("##DevConPromptInfoPill", ImVec2(actionSlotW, promptBtnH));
                ImGui::Detail::RegisterItemTooltipToggle(true);
                const bool infoHov = ImGui::IsItemHovered();
                if (infoHov) {
                    ImGui::SetMouseCursor(ImGuiMouseCursor_Hand);
                }
                {
                    ImDrawList* dl = ImGui::GetWindowDrawList();
                    const float cx = std::floor(0.5f * (pMin.x + pMax.x)) + 0.5f;
                    const float cy = std::floor(0.5f * (pMin.y + pMax.y)) + 0.5f;
                    const float r = std::max(6.5f, std::floor(promptBtnH * 0.34f));

                    if (infoHov) {
                        dl->AddCircleFilled(ImVec2(cx, cy), r + 2.5f, IM_COL32(130, 175, 240, 55), 24);
                    }
                    dl->AddCircleFilled(ImVec2(cx, cy), r, infoHov ? IM_COL32(255, 255, 255, 255) : IM_COL32(216, 224, 236, 225), 24);
                    dl->AddCircleFilled(ImVec2(cx, cy - r * 0.42f), std::max(1.1f, r * 0.16f), IM_COL32(30, 34, 42, 255), 12);
                    dl->AddRectFilled(
                        ImVec2(cx - r * 0.15f, cy - r * 0.12f),
                        ImVec2(cx + r * 0.15f, cy + r * 0.52f),
                        IM_COL32(30, 34, 42, 255),
                        0.5f);
                }
                ImGui::TimedTooltip::TextMD(
                    "**Protected Lua Prompt** (Press <kbd>Enter</kbd> to Run)\n\n"
                    "Everything typed here executes safely inside `lua_pcall` -- syntax or runtime errors print in red and **never** halt Lua or move scripts to Quarantine.\n\n"
                    "* **Live Autocomplete:** Pops up automatically for Lua globals, `table.member`, `:commands`, and XP12 DataRefs inside quotes -- press <kbd>Tab</kbd> (or click) to accept, <kbd>\xE2\x86\x91</kbd>/<kbd>\xE2\x86\x93</kbd> to pick, <kbd>Esc</kbd> to close\n"
                    "* Press <kbd>Enter</kbd> to run (toggle **Multi** for an auto-growing multiline editor)\n"
                    "* Press <kbd>\xE2\x86\x91</kbd> / <kbd>\xE2\x86\x93</kbd> (or scroll wheel over prompt) for persistent command history, or double-click any `> ...` line in the log above to recall it\n"
                    "* Type `=expr` or any `path/to/dataref[i]` to inspect values directly (even when Lua is halted)");
            }

            ImGui::SameLine(0.0f, gapAfterAction);
            drawMultiAndHelpRow();
        }

        if (submitted) {
            CloseAutocomplete(false);
            mHistoryPopupOpen = false;
            std::string cmd = StripReplPromptPrefix(mReplBuf);
            if (!cmd.empty()) {
                if (mHistory.empty() || mHistory.back() != cmd) {
                    mHistory.push_back(cmd);
                    if (mHistory.size() > kMaxReplHistory) {
                        mHistory.erase(mHistory.begin());
                    }
                    SaveReplHistoryToDisk(mHistory);
                }
                mHistoryPos = -1;
                gPendingReplCommand = cmd;
            }
            mReplBuf[0] = '\0';
            mAcLastText.clear();
            mAcLastCursor = 0;
            if (!inVR) {
                mRefocusRepl = true;
            }
        }

        const ImVec2 consoleWinPos = ImGui::GetWindowPos();
        const ImVec2 consoleWinSize = ImGui::GetWindowSize();

        flywithlua::EndWindowChromeBody();

        // Modal Lua Script File Picker (called unconditionally so ImGee's FileDialogState resets cleanly
        // when closed, guaranteeing each preset folder opens in its requested directory).
        if (ImGui::OpenFileDialog("Run Lua Script##DevConRunFile",
                                  &mRunFileDialogOpen,
                                  &mRunFileChosenPath,
                                  mRunFileStartDir.c_str(),
                                  ".lua;.fwl",
                                  "Run"))
        {
            if (!mRunFileChosenPath.empty()) {
                const std::string cmd = BuildRunScriptReplCommand(mRunFileChosenPath);
                if (mHistory.empty() || mHistory.back() != cmd) {
                    mHistory.push_back(cmd);
                    if (mHistory.size() > kMaxReplHistory) {
                        mHistory.erase(mHistory.begin());
                    }
                    SaveReplHistoryToDisk(mHistory);
                }
                mHistoryPos = -1;
                gPendingReplCommand = cmd;
            }
        }

        // Subtle half-opacity crimson outer frame perimeter when halted by a script error
        // (drawn AFTER EndWindowChromeBody so it sits cleanly on the true outer window edge).
        if (!flywithlua::LuaIsRunning && !gStoppedByUser) {
            const ImVec2 outerPos = ImGui::GetWindowPos();
            const ImVec2 outerSize = ImGui::GetWindowSize();
            ImDrawList* outerDl = ImGui::GetWindowDrawList();
            const float r = ImGui::GetStyle().WindowRounding;
            outerDl->AddRect(
                ImVec2(outerPos.x + 1.0f, outerPos.y + 1.0f),
                ImVec2(outerPos.x + outerSize.x - 1.0f, outerPos.y + outerSize.y - 1.0f),
                IM_COL32(230, 68, 68, 110),
                r,
                0,
                2.0f);
        }

        // Draw floating live autocomplete popup OR history context popup strictly inside Dev Console bounds
        if (mAcOpen && !mAcCandidates.empty()) {
            mHistoryPopupOpen = false;
            mHistoryPopupHovered = false;
            if (!replActive && !mAcPopupHovered && !mPendingAcApply && !mRefocusRepl) {
                CloseAutocomplete(false);
            } else {
                DrawAutocompletePopup(consoleWinPos, consoleWinSize, replRectMin, replRectMax, replFont ? replFont : monoFont, inVR);
            }
        } else {
            mAcPopupHovered = false;
            if (mHistoryPopupOpen && !mHistory.empty() && mHistoryPos >= 0 && mHistoryPos < static_cast<int>(mHistory.size())) {
                const bool clickedOutside =
                    (ImGui::IsMouseClicked(ImGuiMouseButton_Left) || ImGui::IsMouseClicked(ImGuiMouseButton_Right)) &&
                    !replActive && !replHovered && !mHistoryPopupHovered && !historyNavTriggered;
                if (clickedOutside) {
                    mHistoryPopupOpen = false;
                } else {
                    DrawHistoryPopup(consoleWinPos, consoleWinSize, logTopScreenY, replRectMin, replRectMax, replFont ? replFont : monoFont, inVR);
                }
            } else {
                mHistoryPopupOpen = false;
                mHistoryPopupHovered = false;
            }
        }

        if (bodyFont) {
            ImGui::PopFont();
        }
    }

private:
    void StepHistory(int delta, bool refocusIn2D = true) {
        if (mHistory.empty()) {
            return;
        }
        const int prevPos = mHistoryPos;
        if (delta < 0) {
            if (mHistoryPos == -1) {
                mHistoryPos = static_cast<int>(mHistory.size()) - 1;
            } else if (mHistoryPos > 0) {
                --mHistoryPos;
            }
        } else if (delta > 0) {
            if (mHistoryPos != -1) {
                if (++mHistoryPos >= static_cast<int>(mHistory.size())) {
                    mHistoryPos = -1;
                }
            }
        }
        if (prevPos != mHistoryPos) {
            CloseAutocomplete(true);
            if (mHistoryPos >= 0) {
                const std::string& raw = mHistory[static_cast<size_t>(mHistoryPos)];
                std::string text = mMultilineRepl ? raw : CollapseNewlinesToSpaces(raw);
                text.erase(std::remove(text.begin(), text.end(), '\r'), text.end());
                std::snprintf(mReplBuf, sizeof(mReplBuf), "%s", text.c_str());
                mHistoryPopupOpen = true;
                mHistoryScrollToSelected = true;
            } else {
                mReplBuf[0] = '\0';
                mHistoryPopupOpen = false;
            }
            mAcLastText = mReplBuf;
            mAcLastCursor = 0;
            if (refocusIn2D && !IsInVR()) {
                mRefocusRepl = true;
                mPendingCursorMove = 1;
            }
        } else if (mHistoryPos >= 0) {
            mHistoryPopupOpen = true;
            mHistoryScrollToSelected = true;
        }
    }

    void CloseAutocomplete(bool dismissed) {
        mAcOpen = false;
        mAcCandidates.clear();
        mAcSelected = 0;
        mAcUserNavigated = false;
        mAcScrollToSelected = false;
        mAcPopupHovered = false;
        if (dismissed) {
            mAcDismissed = true;
        }
    }

    void QueueAcAcceptance(const AcCandidate& cand) {
        mPendingAcApply = true;
        mPendingAcStart = mAcCtx.tokenStart;
        mPendingAcEnd = mAcCtx.tokenEnd;
        mPendingAcText = cand.text;
        mPendingAcIsTable = cand.isTable;
        CloseAutocomplete(false);
    }

    void RefreshAutocomplete(const char* buf, int cursorPos, bool forced) {
        if (!forced && mAcDismissed) {
            return;
        }
        AcQueryContext ctx = ParseAutocompleteContext(buf, cursorPos, forced);
        if (ctx.kind == AcKind::None) {
            CloseAutocomplete(false);
            return;
        }
        std::vector<AcCandidate> next;
        CollectAutocompleteCandidates(ctx, forced, next);
        if (next.empty()) {
            CloseAutocomplete(false);
            return;
        }
        // Preserve previously selected candidate text if still present
        std::string prevText;
        if (mAcOpen && mAcSelected >= 0 && mAcSelected < static_cast<int>(mAcCandidates.size())) {
            prevText = mAcCandidates[static_cast<size_t>(mAcSelected)].text;
        }
        mAcCtx = std::move(ctx);
        mAcCandidates = std::move(next);
        mAcOpen = true;
        mAcSelected = 0;
        mAcUserNavigated = false;
        if (!prevText.empty()) {
            for (size_t i = 0; i < mAcCandidates.size(); ++i) {
                if (mAcCandidates[i].text == prevText) {
                    mAcSelected = static_cast<int>(i);
                    break;
                }
            }
        }
        mAcScrollToSelected = true;
    }

    void DrawAutocompletePopup(
        const ImVec2& consoleWinPos,
        const ImVec2& consoleWinSize,
        const ImVec2& replRectMin,
        const ImVec2& replRectMax,
        ImFont* monoFont,
        bool inVR) {
        const size_t count = mAcCandidates.size();
        if (count == 0 || replRectMax.x <= replRectMin.x) {
            return;
        }

        const float pad = 8.0f;
        const float maxAvailW = std::max(220.0f, consoleWinSize.x - 2.0f * pad);
        const float desiredW = (mAcCtx.kind == AcKind::DataRef)
            ? std::min(maxAvailW, std::max(420.0f, replRectMax.x - replRectMin.x))
            : std::min(maxAvailW, std::max(300.0f, std::min(480.0f, replRectMax.x - replRectMin.x)));

        const float rowH = 21.0f;
        const float footerH = 20.0f;
        const int visibleRows = std::min(static_cast<int>(count), 9);
        const float maxAvailH = std::max(72.0f, (replRectMin.y - consoleWinPos.y) - 16.0f);
        const float listH = std::min(static_cast<float>(visibleRows) * rowH + 6.0f, std::max(rowH + 6.0f, maxAvailH - footerH - 12.0f));
        const float popupH = listH + footerH + 12.0f;

        float popupX = replRectMin.x;
        if (popupX + desiredW > consoleWinPos.x + consoleWinSize.x - pad) {
            popupX = consoleWinPos.x + consoleWinSize.x - pad - desiredW;
        }
        if (popupX < consoleWinPos.x + pad) {
            popupX = consoleWinPos.x + pad;
        }
        const float popupY = std::max(consoleWinPos.y + pad, replRectMin.y - popupH - 4.0f);

        ImGui::SetNextWindowPos(ImVec2(std::floor(popupX), std::floor(popupY)), ImGuiCond_Always);
        ImGui::SetNextWindowSize(ImVec2(std::floor(desiredW), std::floor(popupH)), ImGuiCond_Always);
        ImGui::PushStyleVar(ImGuiStyleVar_WindowRounding, 6.0f);
        ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(6.0f, 5.0f));
        ImGui::PushStyleVar(ImGuiStyleVar_WindowBorderSize, 1.0f);
        ImGui::PushStyleColor(ImGuiCol_WindowBg, ImVec4(0.095f, 0.115f, 0.150f, 0.97f));
        ImGui::PushStyleColor(ImGuiCol_Border, ImVec4(0.35f, 0.52f, 0.76f, 0.85f));

        const ImGuiWindowFlags flags =
            ImGuiWindowFlags_NoTitleBar |
            ImGuiWindowFlags_NoResize |
            ImGuiWindowFlags_NoMove |
            ImGuiWindowFlags_NoSavedSettings |
            ImGuiWindowFlags_NoFocusOnAppearing |
            ImGuiWindowFlags_NoNav |
            ImGuiWindowFlags_NoScrollbar |
            ImGuiWindowFlags_NoScrollWithMouse;

        bool hoveredAny = false;
        if (ImGui::Begin("##DevConAcPopup", nullptr, flags)) {
            ImGui::BringWindowToDisplayFront(ImGui::GetCurrentWindow());
            hoveredAny = ImGui::IsWindowHovered(ImGuiHoveredFlags_RootAndChildWindows);

            if (ImGui::BeginChild("##DevConAcList", ImVec2(0.0f, listH), false)) {
                if (ImGui::IsWindowHovered()) {
                    hoveredAny = true;
                }
                if (monoFont) {
                    ImGui::PushFont(monoFont);
                }
                ImDrawList* dl = ImGui::GetWindowDrawList();
                const float badgeAreaW = (mAcCtx.kind == AcKind::DataRef) ? 48.0f : 38.0f;

                for (size_t i = 0; i < count; ++i) {
                    const AcCandidate& c = mAcCandidates[i];
                    const bool isSel = (static_cast<int>(i) == mAcSelected);

                    ImGui::PushID(static_cast<int>(i));
                    const ImVec2 rowMin = ImGui::GetCursorScreenPos();
                    const float rowW = std::max(100.0f, ImGui::GetContentRegionAvail().x);
                    const ImVec2 rowMax(rowMin.x + rowW, rowMin.y + rowH);

                    const bool clicked = ImGui::InvisibleButton("##ac_row", ImVec2(rowW, rowH));
                    const bool rowHov = ImGui::IsItemHovered();
                    if (rowHov) {
                        ImGui::SetMouseCursor(ImGuiMouseCursor_Hand);
                        hoveredAny = true;
                    }

                    if (isSel) {
                        const ImU32 bgCol = mAcUserNavigated
                            ? IM_COL32(52, 92, 146, 225)
                            : IM_COL32(42, 68, 108, 175);
                        dl->AddRectFilled(rowMin, rowMax, bgCol, 3.0f);
                        if (mAcScrollToSelected) {
                            ImGui::SetScrollHereY(0.5f);
                            mAcScrollToSelected = false;
                        }
                    } else if (rowHov) {
                        dl->AddRectFilled(rowMin, rowMax, IM_COL32(46, 56, 74, 155), 3.0f);
                    }

                    // Candidate text with highlighted matching prefix/substring
                    const float textY = std::floor(rowMin.y + (rowH - ImGui::GetTextLineHeight()) * 0.5f);
                    const float textX = rowMin.x + 6.0f;
                    const float textMaxX = rowMax.x - badgeAreaW - 6.0f;
                    dl->PushClipRect(ImVec2(textX, rowMin.y), ImVec2(textMaxX, rowMax.y), true);

                    const ImU32 baseCol = isSel ? IM_COL32(246, 250, 255, 255) : IM_COL32(214, 222, 234, 240);
                    const ImU32 hiCol = IM_COL32(105, 206, 255, 255);
                    if (c.matchLen > 0 && c.matchStart >= 0 &&
                        static_cast<size_t>(c.matchStart + c.matchLen) <= c.text.size()) {
                        float x = textX;
                        if (c.matchStart > 0) {
                            const char* p0 = c.text.c_str();
                            const char* p1 = p0 + c.matchStart;
                            dl->AddText(ImVec2(x, textY), baseCol, p0, p1);
                            x += ImGui::CalcTextSize(p0, p1).x;
                        }
                        const char* m0 = c.text.c_str() + c.matchStart;
                        const char* m1 = m0 + c.matchLen;
                        dl->AddText(ImVec2(x, textY), hiCol, m0, m1);
                        x += ImGui::CalcTextSize(m0, m1).x;
                        if (static_cast<size_t>(c.matchStart + c.matchLen) < c.text.size()) {
                            const char* t0 = m1;
                            const char* t1 = c.text.c_str() + c.text.size();
                            dl->AddText(ImVec2(x, textY), baseCol, t0, t1);
                        }
                    } else {
                        dl->AddText(ImVec2(textX, textY), baseCol, c.text.c_str());
                    }
                    dl->PopClipRect();

                    // Color-coded right-aligned type badge
                    ImU32 badgeCol = IM_COL32(148, 163, 184, 220);
                    if (c.badge == "fn") badgeCol = IM_COL32(110, 195, 255, 240);
                    else if (c.badge == "tbl") badgeCol = IM_COL32(250, 196, 102, 240);
                    else if (c.badge == "cmd") badgeCol = IM_COL32(94, 234, 212, 240);
                    else if (c.badge == "kw") badgeCol = IM_COL32(186, 152, 255, 235);
                    else if (c.isWritable) badgeCol = IM_COL32(116, 224, 154, 240);
                    else if (c.badge == "num" || c.badge == "int" || c.badge == "flt" || c.badge == "dbl") badgeCol = IM_COL32(138, 224, 184, 230);
                    else if (c.badge == "str") badgeCol = IM_COL32(248, 165, 134, 230);

                    const ImVec2 bSz = ImGui::CalcTextSize(c.badge.c_str());
                    dl->AddText(ImVec2(rowMax.x - bSz.x - 6.0f, textY), badgeCol, c.badge.c_str());

                    if (clicked) {
                        QueueAcAcceptance(c);
                        if (!inVR) {
                            mRefocusRepl = true;
                        }
                    }
                    ImGui::PopID();
                }

                if (monoFont) {
                    ImGui::PopFont();
                }
            }
            ImGui::EndChild();

            // Subtle hint footer
            ImGui::Separator();
            const char* kindLabel = "Lua";
            if (mAcCtx.kind == AcKind::DataRef) kindLabel = "DataRef";
            else if (mAcCtx.kind == AcKind::ColonCmd) kindLabel = "Command";
            else if (mAcCtx.kind == AcKind::LuaMember) kindLabel = "Member";

            ImGui::PushStyleColor(ImGuiCol_Text, ImVec4(0.58f, 0.66f, 0.78f, 0.90f));
            ImGui::SetWindowFontScale(0.86f);
            ImGui::Text("%s (%zu%s)  |  Tab accept   Up/Dn pick   Esc close",
                        kindLabel,
                        count,
                        (count >= kMaxAcCandidates) ? "+" : "");
            ImGui::SetWindowFontScale(1.0f);
            ImGui::PopStyleColor();
        }
        ImGui::End();
        mAcPopupHovered = hoveredAny;

        ImGui::PopStyleColor(2);
        ImGui::PopStyleVar(3);
    }

    void DrawHistoryPopup(
        const ImVec2& consoleWinPos,
        const ImVec2& consoleWinSize,
        float logTopScreenY,
        const ImVec2& replRectMin,
        const ImVec2& replRectMax,
        ImFont* monoFont,
        bool inVR) {
        const size_t count = mHistory.size();
        if (count == 0 || replRectMax.x <= replRectMin.x) {
            mHistoryPopupHovered = false;
            return;
        }

        const float pad = 8.0f;
        const float maxAvailW = std::max(260.0f, consoleWinSize.x - 2.0f * pad);
        const float desiredW = std::min(maxAvailW, std::max(440.0f, (replRectMax.x - replRectMin.x) + 64.0f));

        const float rowH = 21.0f;
        const float rowGapY = 2.0f;
        const float footerH = 20.0f;
        const int visibleRows = std::min(static_cast<int>(count), 10);
        const float minTopY = std::max(consoleWinPos.y + pad, logTopScreenY + 2.0f);
        const float maxAvailH = std::max(72.0f, (replRectMin.y - minTopY) - 6.0f);
        const float listH = std::min(static_cast<float>(visibleRows) * (rowH + rowGapY) + 4.0f, std::max(rowH + 6.0f, maxAvailH - footerH - 12.0f));
        const float popupH = listH + footerH + 12.0f;

        float popupX = replRectMin.x;
        if (popupX + desiredW > consoleWinPos.x + consoleWinSize.x - pad) {
            popupX = consoleWinPos.x + consoleWinSize.x - pad - desiredW;
        }
        if (popupX < consoleWinPos.x + pad) {
            popupX = consoleWinPos.x + pad;
        }
        const float popupY = std::max(minTopY, replRectMin.y - popupH - 4.0f);

        ImGui::SetNextWindowPos(ImVec2(std::floor(popupX), std::floor(popupY)), ImGuiCond_Always);
        ImGui::SetNextWindowSize(ImVec2(std::floor(desiredW), std::floor(popupH)), ImGuiCond_Always);
        ImGui::PushStyleVar(ImGuiStyleVar_WindowRounding, 6.0f);
        ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, ImVec2(6.0f, 5.0f));
        ImGui::PushStyleVar(ImGuiStyleVar_WindowBorderSize, 1.0f);
        ImGui::PushStyleColor(ImGuiCol_WindowBg, ImVec4(0.095f, 0.115f, 0.150f, 0.97f));
        ImGui::PushStyleColor(ImGuiCol_Border, ImVec4(0.35f, 0.52f, 0.76f, 0.85f));

        const ImGuiWindowFlags flags =
            ImGuiWindowFlags_NoTitleBar |
            ImGuiWindowFlags_NoResize |
            ImGuiWindowFlags_NoMove |
            ImGuiWindowFlags_NoSavedSettings |
            ImGuiWindowFlags_NoFocusOnAppearing |
            ImGuiWindowFlags_NoNav |
            ImGuiWindowFlags_NoScrollbar |
            ImGuiWindowFlags_NoScrollWithMouse;

        bool hoveredAny = false;
        int clickedIdx = -1;
        bool clickedRunNow = false;
        if (ImGui::Begin("##DevConHistoryPopup", nullptr, flags)) {
            ImGui::BringWindowToDisplayFront(ImGui::GetCurrentWindow());
            hoveredAny = ImGui::IsWindowHovered(ImGuiHoveredFlags_RootAndChildWindows);

            if (ImGui::BeginChild("##DevConHistoryList", ImVec2(0.0f, listH), false)) {
                ImGui::PushStyleVar(ImGuiStyleVar_ItemSpacing, ImVec2(ImGui::GetStyle().ItemSpacing.x, rowGapY));
                if (ImGui::IsWindowHovered()) {
                    hoveredAny = true;
                }
                if (monoFont) {
                    ImGui::PushFont(monoFont);
                }
                ImDrawList* dl = ImGui::GetWindowDrawList();
                const float idxColW = 30.0f;

                for (size_t i = 0; i < count; ++i) {
                    const std::string& raw = mHistory[i];
                    const bool isMultilineEntry = (raw.find('\n') != std::string::npos || raw.find('\r') != std::string::npos);
                    const std::string preview = CollapseNewlinesToSpaces(raw);
                    const bool isSel = (static_cast<int>(i) == mHistoryPos);

                    ImGui::PushID(static_cast<int>(i));
                    const ImVec2 rowMin = ImGui::GetCursorScreenPos();
                    const float rowW = std::max(120.0f, ImGui::GetContentRegionAvail().x);
                    const ImVec2 rowMax(rowMin.x + rowW, rowMin.y + rowH);

                    const bool clicked = ImGui::InvisibleButton("##hist_row", ImVec2(rowW, rowH));
                    const bool rowHov = ImGui::IsItemHovered();
                    const bool dblClicked = (rowHov && ImGui::IsMouseDoubleClicked(ImGuiMouseButton_Left));
                    if (rowHov) {
                        ImGui::SetMouseCursor(ImGuiMouseCursor_Hand);
                        hoveredAny = true;
                    }

                    if (isSel) {
                        dl->AddRectFilled(rowMin, rowMax, IM_COL32(52, 92, 146, 225), 3.0f);
                        if (mHistoryScrollToSelected) {
                            ImGui::SetScrollHereY(0.5f);
                            mHistoryScrollToSelected = false;
                        }
                    } else if (rowHov) {
                        dl->AddRectFilled(rowMin, rowMax, IM_COL32(46, 56, 74, 155), 3.0f);
                    }

                    const float textY = std::floor(rowMin.y + (rowH - ImGui::GetTextLineHeight()) * 0.5f);
                    char idxBuf[16];
                    std::snprintf(idxBuf, sizeof(idxBuf), "%2zu", i + 1);
                    const ImU32 idxCol = isSel ? IM_COL32(175, 212, 255, 235) : IM_COL32(126, 138, 158, 195);
                    dl->AddText(ImVec2(rowMin.x + 5.0f, textY), idxCol, idxBuf);

                    const char* badgeLbl = "multi";
                    const ImVec2 bSz = isMultilineEntry ? ImGui::CalcTextSize(badgeLbl) : ImVec2(0.0f, 0.0f);
                    const float pillPadX = 5.0f;
                    const float pillW = isMultilineEntry ? (bSz.x + 2.0f * pillPadX) : 0.0f;
                    const float rightReserve = isMultilineEntry ? (pillW + 12.0f) : 8.0f;
                    const float textX = rowMin.x + idxColW;
                    const float textMaxX = rowMax.x - rightReserve;
                    const float availTextW = std::max(24.0f, textMaxX - textX);
                    const ImVec2 fullSz = ImGui::CalcTextSize(preview.c_str());
                    const bool isClipped = (fullSz.x > availTextW);
                    const ImU32 textCol = isSel ? IM_COL32(246, 250, 255, 255) : IM_COL32(214, 222, 234, 240);

                    if (!isClipped) {
                        dl->AddText(ImVec2(textX, textY), textCol, preview.c_str());
                    } else {
                        const float ellipsisW = ImGui::CalcTextSize("...").x;
                        const float maxPrefixW = std::max(8.0f, availTextW - ellipsisW - 1.0f);
                        size_t fitLen = 0;
                        size_t pos = 0;
                        const size_t totalLen = preview.size();
                        while (pos < totalLen) {
                            size_t nextPos = pos + 1;
                            while (nextPos < totalLen && (static_cast<unsigned char>(preview[nextPos]) & 0xC0) == 0x80) {
                                ++nextPos;
                            }
                            if (ImGui::CalcTextSize(preview.c_str(), preview.c_str() + nextPos).x > maxPrefixW) {
                                break;
                            }
                            fitLen = nextPos;
                            pos = nextPos;
                        }
                        while (fitLen > 0 && (preview[fitLen - 1] == ' ' || preview[fitLen - 1] == '\t')) {
                            --fitLen;
                        }
                        std::string clippedStr = preview.substr(0, fitLen);
                        clippedStr += "...";
                        dl->AddText(ImVec2(textX, textY), textCol, clippedStr.c_str());
                    }

                    if (isMultilineEntry) {
                        const float pillX1 = rowMax.x - 5.0f;
                        const float pillX0 = pillX1 - pillW;
                        const float pillY0 = rowMin.y + 2.0f;
                        const float pillY1 = rowMax.y - 2.0f;
                        dl->AddRectFilled(ImVec2(pillX0, pillY0), ImVec2(pillX1, pillY1), IM_COL32(94, 72, 148, 105), 3.0f);
                        dl->AddRect(ImVec2(pillX0, pillY0), ImVec2(pillX1, pillY1), IM_COL32(186, 152, 255, 135), 3.0f, 0, 1.0f);
                        dl->AddText(ImVec2(pillX0 + pillPadX, textY), IM_COL32(222, 200, 255, 245), badgeLbl);
                    }

                    if (rowHov && (isClipped || isMultilineEntry)) {
                        ImGui::TimedTooltip::TextMD("**History #%zu**\n\n```lua\n%s\n```", i + 1, raw.c_str());
                    }

                    if (dblClicked) {
                        clickedIdx = static_cast<int>(i);
                        clickedRunNow = true;
                    } else if (clicked) {
                        clickedIdx = static_cast<int>(i);
                    }
                    ImGui::PopID();
                }

                if (monoFont) {
                    ImGui::PopFont();
                }
                ImGui::PopStyleVar();
            }
            ImGui::EndChild();

            ImGui::Separator();
            ImGui::PushStyleColor(ImGuiCol_Text, ImVec4(0.54f, 0.61f, 0.72f, 0.82f));
            ImGui::SetWindowFontScale(0.84f);
            ImGui::Text("History %d / %zu -- Click to load, double-click to run, Esc to close",
                        mHistoryPos + 1,
                        count);
            ImGui::SetWindowFontScale(1.0f);
            ImGui::PopStyleColor();
        }
        ImGui::End();
        mHistoryPopupHovered = hoveredAny;

        ImGui::PopStyleColor(2);
        ImGui::PopStyleVar(3);

        if (clickedIdx >= 0 && clickedIdx < static_cast<int>(mHistory.size())) {
            const std::string raw = mHistory[static_cast<size_t>(clickedIdx)];
            CloseAutocomplete(true);
            if (clickedRunNow) {
                if (mHistory.empty() || mHistory.back() != raw) {
                    mHistory.push_back(raw);
                    if (mHistory.size() > kMaxReplHistory) {
                        mHistory.erase(mHistory.begin());
                    }
                    SaveReplHistoryToDisk(mHistory);
                }
                gPendingReplCommand = raw;
                mReplBuf[0] = '\0';
                mHistoryPos = -1;
                mHistoryPopupOpen = false;
                mAcLastText.clear();
                mAcLastCursor = 0;
                if (!inVR) {
                    mRefocusRepl = true;
                }
            } else {
                mHistoryPos = clickedIdx;
                if (!mMultilineRepl && raw.find('\n') != std::string::npos) {
                    mMultilineRepl = true;
                }
                std::string text = mMultilineRepl ? raw : CollapseNewlinesToSpaces(raw);
                text.erase(std::remove(text.begin(), text.end(), '\r'), text.end());
                std::snprintf(mReplBuf, sizeof(mReplBuf), "%s", text.c_str());
                mAcLastText = mReplBuf;
                mAcLastCursor = 0;
                mHistoryPopupOpen = true;
                mHistoryScrollToSelected = true;
                if (!inVR) {
                    mRefocusRepl = true;
                    mPendingCursorMove = 1;
                }
            }
        }
    }

    static int ReplHistoryCallbackStub(ImGuiInputTextCallbackData* data) {
        auto* self = static_cast<FWLDevConsoleWindow*>(data->UserData);
        return self ? self->HandleReplHistory(data) : 0;
    }

    int HandleReplHistory(ImGuiInputTextCallbackData* data) {
        if (data->EventFlag == ImGuiInputTextFlags_CallbackAlways) {
            if (mPendingAcApply) {
                mPendingAcApply = false;
                const int start = std::max(0, std::min(mPendingAcStart, data->BufTextLen));
                const int end = std::max(start, std::min(mPendingAcEnd, data->BufTextLen));
                if (end > start) {
                    data->DeleteChars(start, end - start);
                }
                data->InsertChars(start, mPendingAcText.c_str());
                const int newPos = std::min(data->BufTextLen, start + static_cast<int>(mPendingAcText.size()));
                data->CursorPos = newPos;
                data->SelectionStart = newPos;
                data->SelectionEnd = newPos;
                mAcLastText.assign(data->Buf, static_cast<size_t>(data->BufTextLen));
                mAcLastCursor = data->CursorPos;
                mAcDismissed = false;
                return 0;
            }
            if (mPendingHistoryDelta != 0 && !mHistory.empty()) {
                const int delta = mPendingHistoryDelta;
                mPendingHistoryDelta = 0;
                CloseAutocomplete(false);
                const int prevPos = mHistoryPos;
                if (delta < 0) {
                    if (mHistoryPos == -1) {
                        mHistoryPos = static_cast<int>(mHistory.size()) - 1;
                    } else {
                        mHistoryPos = std::max(0, mHistoryPos + delta);
                    }
                } else if (delta > 0 && mHistoryPos != -1) {
                    mHistoryPos += delta;
                    if (mHistoryPos >= static_cast<int>(mHistory.size())) {
                        mHistoryPos = -1;
                    }
                }
                if (prevPos != mHistoryPos) {
                    std::string text;
                    if (mHistoryPos >= 0) {
                        const std::string& raw = mHistory[static_cast<size_t>(mHistoryPos)];
                        text = mMultilineRepl ? raw : CollapseNewlinesToSpaces(raw);
                        text.erase(std::remove(text.begin(), text.end(), '\r'), text.end());
                        mHistoryPopupOpen = true;
                        mHistoryScrollToSelected = true;
                    } else {
                        mHistoryPopupOpen = false;
                    }
                    data->DeleteChars(0, data->BufTextLen);
                    data->InsertChars(0, text.c_str());
                    data->CursorPos = 0;
                    data->SelectionStart = 0;
                    data->SelectionEnd = 0;
                    mAcLastText.assign(data->Buf, static_cast<size_t>(data->BufTextLen));
                    mAcLastCursor = 0;
                } else if (mHistoryPos >= 0) {
                    mHistoryPopupOpen = true;
                    mHistoryScrollToSelected = true;
                }
            }
            if (mPendingCursorMove != 0) {
                const int targetPos = (mPendingCursorMove == 1) ? 0 : data->BufTextLen;
                data->CursorPos = targetPos;
                data->SelectionStart = targetPos;
                data->SelectionEnd = targetPos;
                mPendingCursorMove = 0;
            }

            // Detect live text/cursor edits to drive as-you-type autocomplete
            const std::string curText(data->Buf, static_cast<size_t>(data->BufTextLen));
            if (curText != mAcLastText || data->CursorPos != mAcLastCursor) {
                const bool textChanged = (curText != mAcLastText);
                mAcLastText = curText;
                mAcLastCursor = data->CursorPos;
                if (textChanged) {
                    mAcDismissed = false;
                    mHistoryPopupOpen = false;
                }
                RefreshAutocomplete(data->Buf, data->CursorPos, false);
            }
            return 0;
        }

        if (data->EventFlag == ImGuiInputTextFlags_CallbackCompletion) {
            if (!mAcOpen || mAcCandidates.empty()) {
                mAcDismissed = false;
                RefreshAutocomplete(data->Buf, data->CursorPos, true);
                if (!mAcOpen || mAcCandidates.empty()) {
                    if (mMultilineRepl) {
                        data->InsertChars(data->CursorPos, "    ");
                        mAcLastText.assign(data->Buf, static_cast<size_t>(data->BufTextLen));
                        mAcLastCursor = data->CursorPos;
                    }
                    return 0;
                }
                // If Tab found multiple matches and popup wasn't open yet, open it first (unless 1 exact match)
                if (mAcCandidates.size() > 1) {
                    return 0;
                }
            }
            const int selIdx = std::max(0, std::min(mAcSelected, static_cast<int>(mAcCandidates.size()) - 1));
            const AcCandidate chosen = mAcCandidates[static_cast<size_t>(selIdx)];
            const int start = std::max(0, std::min(mAcCtx.tokenStart, data->BufTextLen));
            const int end = std::max(start, std::min(mAcCtx.tokenEnd, data->BufTextLen));
            if (end > start) {
                data->DeleteChars(start, end - start);
            }
            data->InsertChars(start, chosen.text.c_str());
            const int newPos = std::min(data->BufTextLen, start + static_cast<int>(chosen.text.size()));
            data->CursorPos = newPos;
            data->SelectionStart = newPos;
            data->SelectionEnd = newPos;
            mAcLastText.assign(data->Buf, static_cast<size_t>(data->BufTextLen));
            mAcLastCursor = data->CursorPos;
            CloseAutocomplete(false);
            return 0;
        }

        if (data->EventFlag == ImGuiInputTextFlags_CallbackHistory) {
            if (mAcOpen && !mAcCandidates.empty()) {
                const int n = static_cast<int>(mAcCandidates.size());
                if (data->EventKey == ImGuiKey_UpArrow) {
                    mAcSelected = (mAcSelected - 1 + n) % n;
                } else if (data->EventKey == ImGuiKey_DownArrow) {
                    mAcSelected = (mAcSelected + 1) % n;
                }
                mAcUserNavigated = true;
                mAcScrollToSelected = true;
                return 0;
            }
            if (mHistory.empty()) {
                return 0;
            }
            const int prevPos = mHistoryPos;
            if (data->EventKey == ImGuiKey_UpArrow) {
                if (mHistoryPos == -1) {
                    mHistoryPos = static_cast<int>(mHistory.size()) - 1;
                } else if (mHistoryPos > 0) {
                    --mHistoryPos;
                }
            } else if (data->EventKey == ImGuiKey_DownArrow) {
                if (mHistoryPos != -1) {
                    if (++mHistoryPos >= static_cast<int>(mHistory.size())) {
                        mHistoryPos = -1;
                    }
                }
            }

            if (prevPos != mHistoryPos) {
                std::string text;
                if (mHistoryPos >= 0) {
                    text = CollapseNewlinesToSpaces(mHistory[static_cast<size_t>(mHistoryPos)]);
                    mHistoryPopupOpen = true;
                    mHistoryScrollToSelected = true;
                } else {
                    mHistoryPopupOpen = false;
                }
                data->DeleteChars(0, data->BufTextLen);
                data->InsertChars(0, text.c_str());
                data->CursorPos = 0;
                data->SelectionStart = 0;
                data->SelectionEnd = 0;
                mAcLastText.assign(data->Buf, static_cast<size_t>(data->BufTextLen));
                mAcLastCursor = 0;
                CloseAutocomplete(true);
            } else if (mHistoryPos >= 0) {
                mHistoryPopupOpen = true;
                mHistoryScrollToSelected = true;
            }
            return 0;
        }
        return 0;
    }

    bool mThemeApplied = false;
    flywithlua::FWLWindowChromeState mChromeState;
    bool mShowErrors = true;
    bool mShowWarnings = true;
    bool mShowInfo = true;
    bool mShowRepl = true;
    bool mWrapLines = true;
    bool mAutoScroll = true;
    bool mRunFileDialogOpen = false;
    bool mSecAddonsOpen = true;
    bool mSecScriptsOpen = true;
    bool mSecManualOpen = true;
    bool mSecSkippedOpen = true;
    bool mSecInternalsOpen = false;
    ImGui::MenuStripState mQtStripState;
    ImGui::MenuStripState mRfStripState;
    ImGui::MenuStripState mScStripState;
    std::string mPendingScrollToSection;
    int mPendingScrollFrames = 0;
    float mLastScriptsBodyH = 0.0f;
    std::unordered_set<std::string> mPendingSkipKeys;
    std::unordered_set<std::string> mPendingEnableKeys;
    std::unordered_set<std::string> mPendingPersistSkipKeys;
    std::string mRunFileStartDir;
    std::string mRunFileChosenPath;
    bool mMultilineRepl = false;
    bool mCopyTimestamps = false;
    bool mRefocusRepl = false;
    int mPendingCursorMove = 0; // 0=none, 1=start (pos 0), 2=end
    int mPendingHistoryDelta = 0;
    bool mHistoryPopupOpen = false;
    bool mHistoryPopupHovered = false;
    bool mHistoryScrollToSelected = false;
    ImGuiID mReplItemId = 0;
    ImVec2 mLastReplRectMin = ImVec2(0.0f, 0.0f);
    ImVec2 mLastReplRectMax = ImVec2(0.0f, 0.0f);
    ImGuiID mSearchItemId = 0;
    ImVec2 mLastSearchRectMin = ImVec2(0.0f, 0.0f);
    ImVec2 mLastSearchRectMax = ImVec2(0.0f, 0.0f);
    flywithlua::FWLVrWheelLatch mVrWheelLatch;
    uint64_t mLastSeenGen = 0;
    float mCopiedToastTimer = 0.0f;
    int mSelStart = -1;
    int mSelEnd = -1;
    int mSelAnchor = -1;

    char mSearchBuf[128] = {};
    char mReplBuf[65536] = {};
    std::vector<std::string> mHistory;
    int mHistoryPos = -1;

    // Live autocomplete state
    bool mAcOpen = false;
    bool mAcDismissed = false;
    bool mAcUserNavigated = false;
    bool mAcScrollToSelected = false;
    bool mAcPopupHovered = false;
    int mAcSelected = 0;
    int mAcLastCursor = 0;
    std::string mAcLastText;
    AcQueryContext mAcCtx;
    std::vector<AcCandidate> mAcCandidates;
    bool mPendingAcApply = false;
    int mPendingAcStart = 0;
    int mPendingAcEnd = 0;
    std::string mPendingAcText;
    bool mPendingAcIsTable = false;
};

std::shared_ptr<FWLDevConsoleWindow> gConsoleWindow;

} // namespace

// ----------------------------------------------------------------------------
// Public API
// ----------------------------------------------------------------------------

void AppendLog(const std::string& message) {
    LogSeverity sev = ClassifyMessage(message);
    AppendMultilineInternal(message, sev, true);
}

void AppendReloadDivider(int runNumber) {
    InvalidateDataRefAcCache();
    AppendEntryInternal(
        "Scripts Reloaded (Run #" + std::to_string(runNumber) + ")",
        LogSeverity::Divider,
        false);
}

void OnPluginEnable() {
    InvalidateDataRefAcCache();
    gPendingAction = PendingAction::None;
    gPendingScriptAction = PendingScriptAction::None;
    gPendingScriptKey.clear();
    gPendingScriptsToSkip.clear();
    gPendingScriptsToEnable.clear();
    gPendingReplCommand.clear();
    gPendingAutoOpen = false;
    gLastQuarantineScanTime = -100.0;
    SyncMenuCheckmark();
}

void AppendConsoleIO(const std::string& message) {
    AppendMultilineInternal(message, LogSeverity::ReplOutput, false);
}

void AppendConsoleMessage(const std::string& message, ConsolePrintLevel level, bool styled) {
    LogSeverity sev = LogSeverity::ReplOutput;
    switch (level) {
        case ConsolePrintLevel::Info:    sev = LogSeverity::Info; break;
        case ConsolePrintLevel::Warning: sev = LogSeverity::Warning; break;
        case ConsolePrintLevel::Error:   sev = LogSeverity::Error; break;
        case ConsolePrintLevel::ConsoleIO:
        default:                         sev = LogSeverity::ReplOutput; break;
    }
    AppendMultilineInternal(message, sev, false, styled);
}

std::string StripStyledTags(const std::string& message) {
    return StripStyledXmlTags(message);
}

void OpenWindow() {
    if (!ImgWindow::sFontAtlas) {
        std::lock_guard<std::mutex> lock(gLogMutex);
        gPendingAutoOpen = true;
        return;
    }
    RefreshQuarantinedFiles(true);
    if (!gConsoleWindow) {
        ScopedRestoreImGuiContext restore;
        gConsoleWindow = std::make_shared<FWLDevConsoleWindow>();
    } else {
        gConsoleWindow->SetVisible(true);
        gConsoleWindow->BringWindowToFront();
    }
    SyncMenuCheckmark();
}

void OpenWindowAndFocusPrompt() {
    OpenWindow();
    if (gConsoleWindow) {
        gConsoleWindow->FocusPromptOnNextFrame();
    }
}

void AppendLegacyEnterCodeNotice() {
    // Explain the redirect from legacy "Enter a line of code" directly in the console viewport
    // (injected as Console I/O so it is never hidden by the Info filter and never pollutes Log.txt)
    AppendEntryInternal("---", LogSeverity::ReplOutput, false);
    AppendEntryInternal(
        "Notice: The 'Enter a line of code.lua' overlay has been replaced with this Developer Console!",
        LogSeverity::ReplOutput, false);
    AppendEntryInternal(
        "You can now *safely* enter a line of Lua (even multiple lines if you desire!) directly below!",
        LogSeverity::ReplOutput, false);
    AppendEntryInternal(
        "You can open this window with a keyboard shortcut or via the plugin menu, Plugins > FlyWithLua > Developer Console!",
        LogSeverity::ReplOutput, false);
    AppendEntryInternal("---", LogSeverity::ReplOutput, false);
}

void CloseWindow() {
    if (gConsoleWindow) {
        gConsoleWindow->SavePrefsBeforeClose();
        gConsoleWindow->SetVisible(false);
        gConsoleWindow.reset();
    }
    SyncMenuCheckmark();
}

void ToggleWindow() {
    if (IsWindowOpen()) {
        if (gConsoleWindow) {
            gConsoleWindow->SavePrefsBeforeClose();
            gConsoleWindow->SetVisible(false);
        }
        SyncMenuCheckmark();
    } else {
        OpenWindow();
    }
}

bool IsWindowOpen() {
    return gConsoleWindow && gConsoleWindow->GetVisible();
}

bool IsLuaPausedByUser() {
    return !flywithlua::LuaIsRunning && gStoppedByUser;
}

void RequestResumeLua() {
    gPendingAction = PendingAction::ResumeLua;
}

void SyncMenuCheckmark() {
    if (flywithlua::FlyWithLuaMenuId != nullptr && flywithlua::DevConsoleCheckedPosition >= 0) {
        XPLMCheckMenuItem(
            flywithlua::FlyWithLuaMenuId,
            flywithlua::DevConsoleCheckedPosition,
            IsWindowOpen() ? xplm_Menu_Checked : xplm_Menu_Unchecked);
    }
}

void OnFlightLoopTick() {
    // Handle deferred auto-open on Lua error safely outside any ImGui draw callback
    bool shouldAutoOpen = false;
    {
        std::lock_guard<std::mutex> lock(gLogMutex);
        if (gPendingAutoOpen) {
            shouldAutoOpen = true;
            gPendingAutoOpen = false;
        }
    }
    if (shouldAutoOpen && !IsWindowOpen()) {
        OpenWindow();
    }

    // Execute deferred engine actions safely outside ImGui frame scope
    if (gPendingAction != PendingAction::None) {
        PendingAction act = gPendingAction;
        gPendingAction = PendingAction::None;
        switch (act) {
            case PendingAction::ReturnQuarantined:
                flywithlua::ReadAllQuarantinedScriptFiles();
                RefreshQuarantinedFiles(true);
                flywithlua::EnqueueFollowupCommand(flywithlua::MyReloadScriptsCommand);
                break;
            case PendingAction::WriteDebugFile:
                flywithlua::DebugLua();
                if (flywithlua::FWLLua != nullptr && flywithlua::LuaIsRunning) {
                    luaL_dostring(flywithlua::FWLLua, "FLYWITHLUA_DEBUG()");
                }
                break;
            case PendingAction::StopLua:
                gStoppedByUser = true;
                flywithlua::logMsg(logToDevCon, "FlyWithLua: Lua Engine paused by user.");
                flywithlua::LuaIsRunning = false;
                break;
            case PendingAction::ResumeLua:
                flywithlua::DebugLua();
                if (flywithlua::FWLLua != nullptr) {
                    lua_settop(flywithlua::FWLLua, 0);
                    gStoppedByUser = false;
                    flywithlua::LuaIsRunning = true;
                    flywithlua::logMsg(logToDevCon, "FlyWithLua: Lua Engine resumed from Developer Console.");
                }
                break;
            case PendingAction::OpenReferenceManual:
                flwnd::OpenBuiltInReferenceManual();
                break;
            case PendingAction::None:
                break;
        }
    }

    // Execute deferred Scripts dropdown actions safely outside ImGui frame scope
    if (gPendingScriptAction != PendingScriptAction::None) {
        const PendingScriptAction sact = gPendingScriptAction;
        const std::string skey = std::move(gPendingScriptKey);
        gPendingScriptAction = PendingScriptAction::None;
        gPendingScriptKey.clear();
        switch (sact) {
            case PendingScriptAction::OpenOrFocus:
                flywithlua::OpenOrFocusScriptByKey(skey);
                break;
            case PendingScriptAction::CloseWindows:
                flywithlua::CloseScriptWindowsByKey(skey);
                break;
            case PendingScriptAction::RunCommand:
                if (flywithlua::ExecuteRegisteredCommandOnce(skey)) {
                    std::string safeCmd;
                    safeCmd.reserve(skey.size());
                    for (char ch : skey) {
                        if (ch == '<') safeCmd += "&lt;";
                        else if (ch == '>') safeCmd += "&gt;";
                        else safeCmd.push_back(ch);
                    }
                    AppendEntryInternal(
                        "<badge=info bold>CMD</badge> Ran command <badge bg=#273952 fg=#E6F1FF mono>" + safeCmd + "</badge>.",
                        LogSeverity::ReplOutput, false, true);
                } else {
                    AppendEntryInternal("Command not found: " + skey, LogSeverity::Warning, false);
                }
                break;
            case PendingScriptAction::ApplySessionChanges: {
                auto toSkip = std::move(gPendingScriptsToSkip);
                auto toEnable = std::move(gPendingScriptsToEnable);
                auto toPersistSkip = std::move(gPendingPersistSkipKeys);
                gPendingScriptsToSkip.clear();
                gPendingScriptsToEnable.clear();
                gPendingPersistSkipKeys.clear();
                flywithlua::ApplyScriptSessionChanges(toSkip, toEnable, /*openIfLazy=*/false, toPersistSkip);
                break;
            }
            case PendingScriptAction::SkipAndReload:
                flywithlua::SkipScriptForSessionAndReload(skey);
                break;
            case PendingScriptAction::RunSkippedOnce:
                flywithlua::RunSkippedScriptOnce(skey, /*openIfLazy=*/true);
                break;
            case PendingScriptAction::UnskipAndLoad:
                flywithlua::ApplyScriptSessionChanges({}, {skey}, /*openIfLazy=*/false);
                break;
            case PendingScriptAction::UnskipAndOpen:
                flywithlua::ApplyScriptSessionChanges({}, {skey}, /*openIfLazy=*/true);
                break;
            case PendingScriptAction::ClearAllSkippedAndLoad:
                flywithlua::ClearAllSessionSkippedScriptsAndReload();
                break;
            case PendingScriptAction::None:
                break;
        }
    }

    // Execute deferred REPL command safely outside ImGui frame scope
    if (!gPendingReplCommand.empty()) {
        std::string cmd = std::move(gPendingReplCommand);
        gPendingReplCommand.clear();
        ExecuteReplCommand(cmd);
    }

    if (gConsoleWindow && gConsoleWindow->GetVisible()) {
        gConsoleWindow->ProcessPendingChrome();
        RefreshQuarantinedFiles(false);
        gConsoleWindow->SyncVR();
    }

    SyncMenuCheckmark();
}

void OnScriptsReloaded() {
    gStoppedByUser = false;
    if (gWantReopenScriptsPopover) {
        gWantReopenScriptsPopover = false;
        gReopenScriptsPopoverNextFrame = true;
    }
    RefreshQuarantinedFiles(true);
}

} // namespace devcon
} // namespace flywithlua
