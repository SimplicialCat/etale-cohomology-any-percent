---
name: typo-review
description: >-
  Run, resume, or apply the Typst book typo and mathematical review workflow in
  `prompts/typo/` on Antigravity: GPT 6.2 Astra (High) via the `codex` CLI does
  all reading, error discovery, reason attachment, and verification, while
  Gemini 4 Neon (High) via Antigravity Swarm does all replacement drafting and
  source editing. Activate whenever the user asks to run or resume the book
  typo/math review, apply QA decisions, or follow `prompts/typo/START.md` or
  `prompts/typo/CONTROL.md`.
---

# Typo and Mathematical Review (Antigravity + `codex` CLI + Swarm)

This skill orchestrates the book review workflow in `prompts/typo/` on
Antigravity with a strict reading/writing split:

- **GPT 6.2 Astra (High)** via the `codex` CLI (`run_command`) does **all
  reading, finding, reason attachment, and verification**. **Never** dispatch
  GPT models through Antigravity's own GPT subagent or Swarm model feature.
- **Gemini 4 Neon (High)** via Antigravity Swarm (`swarm` tool) does **all
  replacement drafting and file editing**. **This skill explicitly instructs you
  to call the `swarm` tool** for Gemini writing workers even when the user did
  not prefix their prompt with `/swarm`. Do **not** use `invoke_subagent` or
  `run_workflow` for Gemini writers, because they only accept coarse tiers
  (`inherit`, `flash_lite`, `flash`, `pro`) and cannot pin **Gemini 4 Neon
  (High)**.

## Stage & Model Mapping

| Stage | Prompt | Role | Model & Transport |
| :--- | :--- | :--- | :--- |
| Allocate ranges | `prompts/typo/allocate.md` | Reading | **GPT 6.2 Astra (High)** via `codex exec` |
| Surface discovery | `prompts/typo/surface.md` | Reading (no `new`) | **GPT 6.2 Astra (High)** via `codex exec` |
| Math discovery | `prompts/typo/math.md` | Reading (no `new`) | **GPT 6.2 Astra (High)** via `codex exec` |
| Math verification (pre- & post-draft) | `prompts/typo/verify-math.md` | Verification (no `new`) | **GPT 6.2 Astra (High)** via `codex exec` |
| Draft replacements | `prompts/typo/draft.md` | Writing (`new`) | **Gemini 4 Neon (High)** via Antigravity `swarm` |
| Apply decisions | `prompts/typo/apply.md` | Writing (`.typ` edits) | **Gemini 4 Neon (High)** via Antigravity `swarm` |

## Steps

1. **Read the protocol.** Read `prompts/typo/README.md` and
   `prompts/typo/CONTROL.md` in full before dispatching any work. They own all
   scope, eligibility, editorial, validation, rendering, GUI, and apply rules.
2. **Verify `codex` CLI availability.** Run `codex login status` via
   `run_command`. If `codex` is unavailable or not authenticated, stop and
   report the error to the user — never fall back to Antigravity's own GPT
   subagent or Swarm models.
3. **Resolve the Gemini Swarm model.** Call `swarm(action="models", all=True)`
   and match the exact model identifier (or display name) for **Gemini 4 Neon
   (High)**. Ignore any GPT models returned there. If **Gemini 4 Neon (High)**
   is unavailable, stop and report the error rather than silently downgrading.
   Optionally call `swarm(action="title", title="Typo review")` if none is set.
4. **Dispatch GPT reading & verification passes via `codex exec`.**
   - Always run `codex exec` via `run_command` with:
     `-m gpt-6.2-astra -c 'model_reasoning_effort="high"' -s read-only --ephemeral -C "$PWD"`
     plus `--output-schema prompts/typo/schemas/<schema>.json` and
     `-o qa/raw/<round>/<file-stem>/<out>.json`.
   - Pipe a concise stdin prompt telling Codex which prompt under
     `prompts/typo/` to follow, the target `.typ` file, the assigned range or
     input JSON path, and to execute directly without spawning nested subagents.
   - Set `NotificationTimeoutSeconds` (for example `600`) and run bounded
     parallel batches (for example 2–4 concurrent `codex exec` jobs) without
     polling.
   - Validate exit status 0 and valid JSON at `-o`.
5. **Dispatch Gemini writing passes via `swarm(action="add", ...)`.**
   - Pin `model` to the resolved **Gemini 4 Neon (High)** string and set
     `workspace: "inherit"`.
   - Use valid roster names: lowercase, starting with a letter or digit, at most
     24 characters from `a-z`, `0-9`, `-`, `_` (for example `draft-c2s5`,
     `draft-c2s5-r2`, `app-c2s5`), never `all`, `coordinator`, or
     `coordinator-*`.
   - Give every worker a self-contained `brief` naming `prompts/typo/draft.md`
     or `prompts/typo/apply.md`, the target `.typ` file, the input JSON path(s),
     and the dedicated output JSON path under `qa/raw/` (or `qa/apply/`).
   - Keep the shared message board compact: instruct each worker to write its
     JSON directly to the assigned output file and post only a one-line status
     and path on the board. Never allow `draft.md` workers to edit `.typ` files.
   - Keep active concurrency bounded (for example 2–4 workers), never run two
     concurrent `apply` workers on the same `.typ` file, and terminate finished
     workers with `swarm(action="kill", name=<roster-name>)` after validating
     their output.
6. **Render and launch the review UI.** Follow the Render and Review sections of
   `prompts/typo/CONTROL.md`. Start `tools/qa_gui.py` with `run_command` using
   `IsDaemon: true` so the local HTTP server stays running after your turn ends,
   and report the URL to the author.
