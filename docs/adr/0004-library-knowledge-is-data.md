# Library knowledge lives in model files, never in engine code

Facts such as "malloc may return NULL" or "syslog is not async-signal-safe" are Model data files shipped with the engine and extendable per project. Engine code must not name functions of an analysed project, and benchmark targets must never appear in shipped models: otherwise rediscovering a historic CVE would prove nothing.
