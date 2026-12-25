#ifndef _FLYWITHLUA_H_
#define _FLYWITHLUA_H_

// (Open)GL
#include "SystemGL.h"

#include <string>
#include <vector>
#include <lua.hpp>

// Fmod insperation from Camille Bachmann
// https://bitbucket.org/Squirrel_FS/fmodplugin/src/master/

// include Fmod
#include "fmod.h"
#include "fmod_studio.h"
#include "fmod_errors.h"
#include "FmodIntegration.h"

#include "XPLMSound.h"
#include "XPLMMenus.h"
#include "XPLMUtilities.h"

//Teddii: Enum fuer "logMsg"
enum ELogType
{
    logToAll    = 0,
    logToDevCon = 1
};

namespace flywithlua {

void logMsg (ELogType logType, std::string message ); //Teddii: added parameter logType //void logMsg ( std::string message );
std::string ShortenPluginPathsInMessage(const std::string& message);
void CopyDataRefsToLua( void );
void CopyDataRefsToXPlane( void );

/**
 * Log the error message and stop FlyWithLua.
 *
 * This is a very rudimentary error handling function at this time, as it doesn't do anything to interrupt Lua execution
 * if it is called from within Lua code. Hopefully this will improve in future. It is recommended to use this function
 * instead of simply setting LuaIsRunning to false because it would make transition to the new error handling simpler.
 *
 * @param message Message to report.
 */
void panic(const std::string& message);

extern bool LuaIsRunning;                       // Are we working with Lua?
extern bool WeAreNotInDrawingState;
extern lua_State   *FWLLua;

extern std::string systemDir;
extern std::string pluginMainDir;
extern std::string scriptDir;
extern std::string quarantineDir;
const char* GetPluginVersionNo();
extern bool ReadAllScriptFiles();
extern int found_bad_function_script;
extern void DebugLua();
extern void process_read_ini_file();
extern int developer_mode;
extern int dev_console_auto_open_on_error;
extern int max_macros_per_menu;
extern int verbose_logging_mode;
extern int imgui_debug_popup;
extern int imgui_mouse_cursors;
extern int imgui_font_size1;
extern int imgui_font_size2;
extern int imgui_font_size3;
extern int proggy_clean_default;
extern int use_custom_fonts;
extern int enable_script_subfolders;
extern int subfolder_sets_script_directory;
extern int check_for_updates;
extern std::string skipped_update_version;
extern long long remind_update_after_epoch;
extern std::string disabled_scripts_pref;
extern std::string bundled_stubs_seeded_pref;
extern std::string imgui_custom_font1;
extern std::string imgui_custom_font2;
extern std::string imgui_custom_font3;
extern XPLMMenuID FlyWithLuaMenuId;
extern int ReferenceManualCheckedPosition;
extern int LuiGeeGuideCheckedPosition;
extern int ModernXplmGuideCheckedPosition;
extern int DevConsoleCheckedPosition;

// Canonical X-Plane commands for UI buttons (invoked via EnqueueFollowupCommand
// from ImGui draw callbacks so business logic runs cleanly at the top of the
// next flight-loop callback rather than inside an ImGui draw callback).
extern XPLMCommandRef MyReloadScriptsCommand;
extern XPLMCommandRef MyToggleDevConsoleCommand;
extern XPLMCommandRef MyToggleMacroBrowserCommand;
void EnqueueFollowupCommand(XPLMCommandRef cmd);

struct MacroSummary {
    int index = -1;
    std::string name;
    bool isSwitch = false;
    bool isATC = false;
    bool isChecked = false;
    bool hasCommandRef = false;
};

std::vector<MacroSummary> GetMacroSummaries();
void TriggerMacroByIndex(int index);
void RebuildAllMacroMenus();
int GetEffectiveMacrosPerMenu();

enum class ScriptOrigin {
    Internal = 0,
    UserScript = 1,
    SubfolderAddon = 2,
    ManualRun = 3
};

struct ScriptCommandInfo {
    std::string name;
    std::string description;
};

struct LoadedScriptSummary {
    std::string key;
    std::string fullPath;
    std::string displayName;
    std::string stubTargetPath; // Non-empty when this Scripts/ file is a run_script() launcher stub
    ScriptOrigin origin = ScriptOrigin::UserScript;
    int loadOrder = 0;
    std::vector<std::string> macros;
    std::vector<std::string> commands;
    std::vector<ScriptCommandInfo> commandInfos;
    int openActionMacroIndex = -1; // Switch macro or unambiguous single macro index (-1 if none)
    bool openActionIsSwitch = false;
    bool openActionChecked = false;
    int visibleWindowCount = 0;
    int totalWindowCount = 0;
    bool persistentDisabled = false; // True when script is marked disabled in settings (fwl_prefs.ini)
    bool skipNextReloadOnce = false; // True when script is latched Skip Once for the next Reload Scripts only
    bool runningOnce = false;        // True when loaded via Run Once (returns to Disabled on next Reload Scripts)
};

struct SkippedScriptSummary {
    std::string key;
    std::string fullPath;
    std::string displayName;
    ScriptOrigin origin = ScriptOrigin::UserScript;
    bool isSubfolder = false;
    bool hadOpenAction = false;
    bool isPersistent = false;
    bool skippedOnce = false;        // True when skipped for this load only (auto-loads on next Reload Scripts)
};

enum class ScriptOpenResult {
    None = 0,
    FocusedWindow = 1,
    OpenedViaMacro = 2
};

std::string ResolveScriptOwnerKeyForLua(lua_State* L);
std::vector<LoadedScriptSummary> GetLoadedScriptSummaries();
std::vector<SkippedScriptSummary> GetSessionSkippedScripts();
ScriptOpenResult OpenOrFocusScriptByKey(const std::string& key, std::string* outMacroName = nullptr);
bool CloseScriptWindowsByKey(const std::string& key);
bool ExecuteRegisteredCommandOnce(const std::string& commandName);
void LoadPersistentDisabledScriptsFromPref(const std::string& rawPref);
void LoadBundledStubsSeededFromPref(const std::string& rawPref);
bool SetSkippedScriptPersistent(const std::string& key, bool persistent);
bool SetScriptAutoLoadDisabled(const std::string& key, bool disabled);
bool SetScriptSkipNextReloadOnce(const std::string& key, bool skipOnce);
void ApplyScriptSessionChanges(const std::vector<std::string>& keysToSkip,
                               const std::vector<std::string>& keysToEnable,
                               bool openIfLazy = false,
                               const std::vector<std::string>& keysToPersistSkip = {});
void RunSkippedScriptOnce(const std::string& key, bool openIfLazy = true);
void SkipScriptForSessionAndReload(const std::string& key);
void UnskipScriptForSessionAndReload(const std::string& key);
void ClearAllSessionSkippedScriptsAndReload();
bool IsPathInsideScriptsDir(const std::string& pathOrRel);
std::vector<std::string> GetQuarantinedScriptPaths();
bool MoveScriptOrSubfolderToQuarantine(const std::string& pathOrRel, std::string* outMovedDest = nullptr);
bool ReturnQuarantinedScriptOrSubfolder(const std::string& relPath, std::string* outMovedDest = nullptr);
}

#endif
