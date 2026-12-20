# AI assistance

`fracture assist` gives findings of the last scan to a command that runs an AI model, and shows what it suggests: explanations, contracts the code seems to rely on, drafts of tests, and an order to look at the findings in. It is optional, and nothing else in Fracture uses it.

```sh
fracture assist                      # the best findings of the first three groups
fracture assist F9a096a8b2bf78991 --kind explanation
fracture assist --show-prompt        # print what would be sent, and send nothing
fracture assist --command 'my-model --json'
```

**It gives source code to the command**: the lines around every step of each finding. With the default command they go to Anthropic. Use `--show-prompt` first if the code is not public.

## What to rely on

- Suggestions are unproven. They are saved in `.fracture/assist.json`, apart from the scan, and cannot add or change a finding, its confidence or its classification.
- Each must cite at least one line and quote it in full. If the file is not part of the scan, or the line says something else, the suggestion is rejected and listed as such. This proves that the line exists, not that the text about it is right.
- Draft tests are never run. To support a finding with one, read it, then use `fracture verify`.

## The command

It runs with `/bin/sh -c`, in an empty temporary directory, with the prompt as input, and must print a JSON object (text around it is ignored). The prompt itself describes the format. The default is

    claude -p --tools '' --strict-mcp-config --safe-mode

The analysed code may contain text that tries to instruct the model. The default therefore gives it no tools and ignores project settings, and the prompt marks the code as untrusted. Your own command should do the same.
