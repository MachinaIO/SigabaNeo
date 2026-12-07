"""The research controller's v2 local state (docs/RESEARCH_PROTOCOL_V2.md): one SQLite database
under `SIGABA_HOME/state/`. Durable research state lives on GitHub (`main`, `records`, PRs and
comments); this database tracks local planned tasks, worktrees, single-use dispatches, hook
bindings, verifications and usage metrics."""

from __future__ import annotations

import json
import sqlite3
from pathlib import Path

SCHEMA = """
CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT);
CREATE TABLE IF NOT EXISTS tasks (
  task_id TEXT PRIMARY KEY, repo TEXT, goal TEXT, domain TEXT, priority INTEGER DEFAULT 3,
  target TEXT, target_params TEXT, target_bound TEXT, descriptor TEXT,
  branch TEXT, worktree TEXT, push_remote TEXT, pr INTEGER, pr_url TEXT,
  state TEXT, reason TEXT, outcome TEXT, gate_retries INTEGER DEFAULT 0,
  created REAL, updated REAL, settled REAL);
CREATE TABLE IF NOT EXISTS dispatches (
  dispatch_id TEXT PRIMARY KEY, task_id TEXT, session_id TEXT, provider TEXT,
  worker_id TEXT, state TEXT, created REAL, deadline REAL, grace_until REAL,
  ended REAL, prompt_file TEXT, usage TEXT);
CREATE TABLE IF NOT EXISTS verifications (
  id INTEGER PRIMARY KEY AUTOINCREMENT, task_id TEXT, time REAL,
  digest TEXT, ok INTEGER, statuses TEXT);
CREATE TABLE IF NOT EXISTS approvals (
  digest TEXT PRIMARY KEY, dir TEXT, time REAL, who TEXT);
CREATE TABLE IF NOT EXISTS events (
  id INTEGER PRIMARY KEY AUTOINCREMENT, time REAL, kind TEXT,
  task_id TEXT, session TEXT, data TEXT);
"""

MIGRATIONS = {
    "tasks": [
        ("domain", "TEXT"),
        ("priority", "INTEGER DEFAULT 3"),
        ("target", "TEXT"),
        ("target_params", "TEXT"),
        ("target_bound", "TEXT"),
        ("outcome", "TEXT"),
        ("gate_retries", "INTEGER DEFAULT 0"),
        ("updated", "REAL"),
        ("settled", "REAL"),
    ],
    "dispatches": [
        ("session_id", "TEXT"),
        ("provider", "TEXT"),
        ("worker_id", "TEXT"),
        ("grace_until", "REAL"),
        ("prompt_file", "TEXT"),
        ("usage", "TEXT"),
    ],
}


class State:
    def __init__(self, path: Path):
        path.parent.mkdir(parents=True, exist_ok=True)
        self.db = sqlite3.connect(str(path), timeout=30, isolation_level=None)
        self.db.row_factory = sqlite3.Row
        self.db.execute("PRAGMA journal_mode=WAL")
        self.db.executescript(SCHEMA)
        self._migrate()

    def _migrate(self) -> None:
        """Add any v2 columns missing from an existing v1 SQLite database and retire legacy v1
        tasks that have no v2 target."""
        for table, cols in MIGRATIONS.items():
            existing = {r["name"] for r in self.db.execute(f"PRAGMA table_info({table})").fetchall()}
            for col, typ in cols:
                if col not in existing:
                    self.db.execute(f"ALTER TABLE {table} ADD COLUMN {col} {typ}")
        self.db.execute(
            "UPDATE tasks SET state='cancelled', reason=COALESCE(reason, 'retired on v1->v2 migration') "
            "WHERE target IS NULL AND state IN ('planned','running','ready')"
        )

    def x(self, sql: str, *args):
        return self.db.execute(sql, args)

    def one(self, sql: str, *args) -> dict | None:
        r = self.db.execute(sql, args).fetchone()
        return dict(r) if r else None

    def all(self, sql: str, *args) -> list[dict]:
        return [dict(r) for r in self.db.execute(sql, args).fetchall()]

    def get(self, key: str, default=None):
        r = self.one("SELECT value FROM meta WHERE key=?", key)
        return json.loads(r["value"]) if r else default

    def put(self, key: str, value) -> None:
        self.x("INSERT INTO meta(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET "
               "value=excluded.value", key, json.dumps(value))

    def transaction(self):
        return _Tx(self.db)

    # -- tasks -----------------------------------------------------------------------------------
    def task(self, task_id: str) -> dict | None:
        t = self.one("SELECT * FROM tasks WHERE task_id=?", task_id)
        if t is None:
            ts = self.all("SELECT * FROM tasks WHERE task_id LIKE ?", task_id + "%")
            t = ts[0] if len(ts) == 1 else None
        if t:
            t["descriptor"] = json.loads(t["descriptor"])
        return t

    def tasks(self, where: str = "1", *args) -> list[dict]:
        out = self.all(f"SELECT * FROM tasks WHERE {where} ORDER BY priority ASC, created ASC", *args)
        for t in out:
            t["descriptor"] = json.loads(t["descriptor"])
        return out

    def update_task(self, task_id: str, **kw) -> None:
        cols = ", ".join(f"{k}=?" for k in kw)
        self.x(f"UPDATE tasks SET {cols} WHERE task_id=?", *kw.values(), task_id)

    # -- dispatches ------------------------------------------------------------------------------
    def dispatch(self, dispatch_id: str) -> dict | None:
        d = self.one("SELECT * FROM dispatches WHERE dispatch_id=?", dispatch_id)
        if d and d.get("usage"):
            d["usage"] = json.loads(d["usage"])
        return d

    def dispatches(self, where: str = "1", *args) -> list[dict]:
        out = self.all(f"SELECT * FROM dispatches WHERE {where} ORDER BY created ASC", *args)
        for d in out:
            if d.get("usage"):
                d["usage"] = json.loads(d["usage"])
        return out

    def update_dispatch(self, dispatch_id: str, **kw) -> None:
        if "usage" in kw and isinstance(kw["usage"], dict):
            kw["usage"] = json.dumps(kw["usage"])
        cols = ", ".join(f"{k}=?" for k in kw)
        self.x(f"UPDATE dispatches SET {cols} WHERE dispatch_id=?", *kw.values(), dispatch_id)

    def dispatch_by_worker(self, worker_id: str) -> dict | None:
        d = self.one("SELECT * FROM dispatches WHERE worker_id=? AND state IN ('running','reported','expired') "
                     "ORDER BY created DESC LIMIT 1", worker_id)
        if d and d.get("usage"):
            d["usage"] = json.loads(d["usage"])
        return d

    def event(self, now: float, kind: str, task_id: str | None, session: str | None,
              data: dict) -> None:
        self.x("INSERT INTO events(time,kind,task_id,session,data) VALUES(?,?,?,?,?)",
               now, kind, task_id, session, json.dumps(data)[:20000])


class _Tx:
    def __init__(self, db):
        self.db = db
        self._nested = False

    def __enter__(self):
        self._nested = self.db.in_transaction
        if not self._nested:
            self.db.execute("BEGIN IMMEDIATE")
        return self

    def __exit__(self, et, ev, tb):
        if not self._nested:
            self.db.execute("ROLLBACK" if et else "COMMIT")
        return False
