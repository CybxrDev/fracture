# Target code only runs inside a sandbox, on private copies

Benchmarks and verification must build and run old, deliberately vulnerable software. That must never affect the machine it happens on, so all of it runs through `scripts/sandboxed`: writes confined to the project's work directory, no outside network, no personal files, no signals to other programs, no system `ssh`. We use the operating system's own sandbox (`sandbox-exec` on macOS, `bubblewrap` on Linux) because Docker needs a VM on macOS, which takes too much memory alongside the builds. The wrapper refuses to run when no sandbox is available.

What target code may reach is a list of what is allowed, not of what is forbidden, for system services (macOS) and environment variables. Forbidding single programs had left `open`, the clipboard service and the caller's session tokens within reach.
