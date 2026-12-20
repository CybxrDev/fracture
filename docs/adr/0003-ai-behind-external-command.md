# AI assistance runs through an external command and cannot create findings

AI is reached by running a configurable command (default `claude -p`, without tools) with a prompt on stdin and JSON on stdout, never by linking a vendor SDK. It stays optional, needs no key handling, and is testable with a fake script. Output is stored as Suggestions; any cited location that does not exist in the scanned source is rejected, and nothing AI returns can change a Finding's Classification.
