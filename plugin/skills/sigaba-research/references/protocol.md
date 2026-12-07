# Protocol records (v2 summary)

The authoritative text is `docs/RESEARCH_PROTOCOL_V2.md` in the core; the schemas are
`schemas/research-*.schema.json`. The controller validates everything; this page lists the fields
you supply.

| Record | You supply | Where it lives |
| --- | --- | --- |
| Goal (`goal prepare --file`) | `schema` (`sigaba.goal.v2`), `kind` (`primitive`, `assumption`, `statement`), `title`, `roots` (`prop:…`), `definitions` (`definition:…`), `objective` (`minimize_cost`, `lower_strength`, `prove`, `refute`, `decide`; `threshold`), `policy` (`forbidden_routes`, `intent`), `parent` | note `dag/Notes/goal-<fingerprint>.md` on `main` |
| Task (`propose --file`, auto P1–P5) | `schema` (`sigaba.task.v2`), `task_id`, `goal`, `target`, `target_params`, `target_bound`, `domain`, `title`, `scope`, `related` | **authoritative** in the first commit of `research/<task_id>` (displayed in PR body) |
| Report (worker: `.sigaba/report.json`) | `outcome` (`done`, `unresolved`, `blocked`), `summary`, `established`, `attempted`, `blockers`, `follow_ups`, `files`, `falsification` | PR comment (`sigaba-report-v1`) |
| Summary (auto-generated on `done`) | generated from the report | note `dag/Notes/task-<id8>-<slug>.md`, merged with ready PR |

States of a task (operational, never mathematical): `planned`, `running`, `ready`, `merged`,
`cancelled`, `blocked`. Mathematical status (`Proved`, `Disproved`, `Open`, `Drifted`) comes only
from the records.
