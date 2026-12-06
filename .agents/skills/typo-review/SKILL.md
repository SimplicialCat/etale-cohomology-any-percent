---
name: typo-review
description: >-
  Run, resume, or apply the Typst book typo and mathematical review workflow in
  `prompts/typo/` using Antigravity Swarm workers pinned to Gemini 4 Neon
  (Medium) and Gemini 4 Neon (High). Activate whenever the user asks to run or
  resume the book typo/math review, apply QA decisions, or follow
  `prompts/typo/START.md` or `prompts/typo/CONTROL.md`.
---

# Typo and Mathematical Review (Antigravity Swarm)

This skill orchestrates the book review workflow in `prompts/typo/` on
Antigravity. **This skill explicitly instructs you to call the `swarm` tool**
even when the user did not prefix their prompt with `/swarm`.

Use `swarm` — **not** `invoke_subagent` or `run_workflow` — for every review,
allocation, verification, and apply worker. Standard subagents and workflows
only accept coarse model tiers (`inherit`, `flash_lite`, `flash`, `pro`) and
cannot pin individual workers to **Gemini 4 Neon (Medium)** vs
**Gemini 4 Neon (High)**.

## Model Pinning

| Stage | Prompt | Target model |
| :--- | :--- | :--- |
| Allocate ranges | `prompts/typo/allocate.md` | **Gemini 4 Neon (High)** |
| Surface review | `prompts/typo/surface.md` | **Gemini 4 Neon (Medium)** |
| Math review | `prompts/typo/math.md` | **Gemini 4 Neon (High)** |
| Verify math | `prompts/typo/verify-math.md` | **Gemini 4 Neon (High)** |
| Apply decisions | `prompts/typo/apply.md` | **Gemini 4 Neon (Medium)** for surface-only files; **Gemini 4 Neon (High)** if any math finding is involved |

## Steps

1. **Read the protocol.** Read `prompts/typo/README.md` and
   `prompts/typo/CONTROL.md` in full before dispatching any work. They own all
   scope, eligibility, editorial, validation, rendering, GUI, and apply rules.
2. **Resolve exact Swarm model names.** Call `swarm(action="models", all=True)`
   and match the exact model names (or display names) for
   **Gemini 4 Neon (Medium)** and **Gemini 4 Neon (High)**. If either model or
   effort level is unavailable, stop and report the error to the user rather
   than silently downgrading or substituting another model.
3. **Initialize the swarm (optional).** Call
   `swarm(action="title", title="Typo review")` if no swarm title is set.
4. **Dispatch workers with `swarm(action="add", ...)`.**
   - Pass the resolved `model` string for each worker's stage and set
     `workspace: "inherit"`.
   - Use valid roster names: lowercase, starting with a letter or digit, at most
     24 characters from `a-z`, `0-9`, `-`, `_` (including any `-<k>` suffix),
     and never `all`, `coordinator`, or `coordinator-*` (for example
     `alloc-c2s5`, `surf-c2s5-01`, `math-c2s5-01`, `ver-c2s5`, `app-c2s5`).
   - Because workers start with a clean context, make every `brief`
     self-contained: name the prompt file to follow, the target `.typ` file, the
     assigned range or findings, the dedicated JSON output path under `qa/raw/`
     (or `qa/apply/`), and the completion rule.
   - Because swarm briefs and board messages are public to all members, instruct
     every discovery worker (`allocate`, `surface`, `math`, `verify-math`) to
     write its JSON directly to its assigned file under `qa/raw/` without
     editing any `.typ` source file, and to post only a one-line status and the
     output path on the board.
   - Keep active worker concurrency bounded (for example 2–4 concurrent
     workers). For `apply`, never run two concurrent workers on the same `.typ`
     file.
   - Once a worker's output file has been read and validated, call
     `swarm(action="kill", name=<roster-name>)` so finished workers do not
     accumulate across the book.
5. **Render and launch the review UI.** Follow the Render and Review sections of
   `prompts/typo/CONTROL.md`. Start `tools/qa_gui.py` with `run_command` using
   `IsDaemon: true` so the local HTTP server stays running after your turn ends,
   and report the URL to the author.
