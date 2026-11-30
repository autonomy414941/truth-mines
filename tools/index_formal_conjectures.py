#!/usr/bin/env python3
"""Index problem statements from a local Formal Conjectures checkout.

Parses `@[category ...]` attributes and links each attribute block to its
following Lean declaration so mining and prioritization pipelines can query
open conjectures deterministically.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import dataclasses
import json
import os
import pathlib
import re
import subprocess
import sys
from urllib.error import HTTPError, URLError
from urllib.parse import urlsplit, urlunsplit
from urllib.request import Request, urlopen

ATTR_START_RE = re.compile(r"@\[")
CATEGORY_RE = re.compile(r"\bcategory\s+([^,\]]+)")
AMS_RE = re.compile(r"\bAMS\s+([0-9][0-9\s]*)")
QUESTION_RE = re.compile(r"(?:^|[,\s])question(?=$|[,\s\]])")
FORMAL_PROOF_RE = re.compile(r'\bformal_proof\b[^"]*"([^"]+)"')

IDENT_HEAD = r"(?:«[^»]+»|(?:[^\W\d]|_)[\w'?!]*)"
IDENT_SEG = r"(?:«[^»]+»|[\w'?!]+)"
QUAL_NAME = rf"{IDENT_HEAD}(?:\.{IDENT_SEG})*"
ATTR_BLOCK = r"@\[[^\]]*\]"
DECL_PREFIX = rf"(?:{ATTR_BLOCK}\s*|(?:private|protected|public|noncomputable|nonrec|unsafe|partial|meta)\s+)"

NAMESPACE_RE = re.compile(rf"^\s*namespace\s+({QUAL_NAME})")
SECTION_RE = re.compile(rf"^\s*(?:{ATTR_BLOCK}\s*)*(?:public\s+|noncomputable\s+)*section(?:\s+({QUAL_NAME}))?\b")
END_RE = re.compile(rf"^\s*end(?:\s+({QUAL_NAME}))?\s*$")
DECL_RE = re.compile(
    rf"^\s*(?P<mods>(?:{DECL_PREFIX})*)"
    rf"(?:"
    rf"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|axiom|opaque)\s+(?P<name>{QUAL_NAME})"
    rf"|(?P<ex_kind>example)(?=\s|:|\(|\[|\{{|$)"
    rf"|(?P<inst_kind>instance)(?:\s+(?P<inst_name>{QUAL_NAME}))?(?=\s|:|\(|\[|\{{|$)"
    rf")"
)
TOP_BOUNDARY_RE = re.compile(
    rf"^(?:{DECL_PREFIX})*"
    r"(?:theorem|lemma|def|abbrev|example|instance|structure|inductive|class|axiom|opaque|namespace|section|end)\b"
)


def _split_lean_name(name: str) -> list[str]:
    return re.findall(r"«[^»]+»|[^.]+", name)


@dataclasses.dataclass(frozen=True)
class UpstreamActivityItem:
    number: int
    kind: str  # "pr" or "issue"
    state: str
    title: str
    url: str
    files: tuple[str, ...] = ()
    head_ref: str = ""
    body_excerpt: str = ""


@dataclasses.dataclass(frozen=True)
class UpstreamMatch:
    number: int
    state: str
    title: str
    url: str
    matched_by: tuple[str, ...]


@dataclasses.dataclass(frozen=True)
class ConjectureRecord:
    source: str
    path: str
    line: int
    declaration: str
    kind: str
    category: str
    is_question: bool
    ams: tuple[int, ...]
    has_sorry: bool
    formal_proof: str | None = None
    source_repo: str | None = None
    source_commit: str | None = None
    upstream_prs: tuple[UpstreamMatch, ...] | None = None
    upstream_issues: tuple[UpstreamMatch, ...] | None = None


GENERIC_NAMESPACES = frozenset(
    {
        "formalconjectures",
        "conjecture",
        "conjectures",
        "problem",
        "problems",
        "main",
        "basic",
        "nat",
        "int",
        "real",
        "complex",
        "list",
        "set",
        "finset",
        "open",
        "test",
    }
)

GITHUB_GRAPHQL_URL = "https://api.github.com/graphql"
GITHUB_API_BASE = "https://api.github.com"
TOKEN_RE = re.compile(r"[a-z0-9]+")


def _parse_github_owner_repo(repo_url: str | None) -> tuple[str, str] | None:
    if not repo_url:
        return None
    raw = repo_url.strip()
    if not raw:
        return None
    if "/" in raw and not raw.startswith(("http://", "https://", "ssh://", "git@")):
        parts = raw.strip("/").split("/")
        if len(parts) == 2 and parts[0] and parts[1]:
            repo = parts[1][:-4] if parts[1].endswith(".git") else parts[1]
            return parts[0], repo
        return None
    if raw.startswith("git@github.com:"):
        path = raw[len("git@github.com:") :].strip("/")
        parts = path.split("/")
        if len(parts) >= 2 and parts[0] and parts[1]:
            repo = parts[1][:-4] if parts[1].endswith(".git") else parts[1]
            return parts[0], repo
        return None
    parts_url = urlsplit(raw)
    if (parts_url.hostname or "").lower() != "github.com":
        return None
    segs = [s for s in parts_url.path.strip("/").split("/") if s]
    if len(segs) < 2:
        return None
    repo = segs[1][:-4] if segs[1].endswith(".git") else segs[1]
    return segs[0], repo


def _http_json(
    url: str,
    *,
    token: str | None = None,
    payload: dict[str, object] | None = None,
    timeout: int = 30,
) -> dict[str, object] | list[object]:
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": "truth-mines-index-formal-conjectures",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"
    data: bytes | None = None
    if payload is not None:
        headers["Content-Type"] = "application/json"
        data = json.dumps(payload).encode("utf-8")
    req = Request(url, data=data, headers=headers)
    try:
        with urlopen(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except HTTPError as exc:
        raise RuntimeError(f"GitHub API request failed (HTTP {exc.code}) for {url}") from exc
    except URLError as exc:
        raise RuntimeError(f"GitHub API network error ({type(exc).__name__}) for {url}") from exc


def fetch_github_activity(
    owner: str,
    repo: str,
    *,
    states: str = "open",
    token: str | None = None,
    max_pages: int = 50,
    timeout: int = 30,
) -> list[UpstreamActivityItem]:
    """Fetch upstream GitHub pull requests (with changed file paths when token is set) and issues."""
    resolved_token = token if token is not None else (os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN"))
    if resolved_token:
        return _fetch_github_activity_graphql(
            owner, repo, states=states, token=resolved_token, max_pages=max_pages, timeout=timeout
        )
    return _fetch_github_activity_rest(
        owner, repo, states=states, max_pages=max_pages, timeout=timeout
    )


def _fetch_github_activity_graphql(
    owner: str,
    repo: str,
    *,
    states: str,
    token: str,
    max_pages: int,
    timeout: int,
) -> list[UpstreamActivityItem]:
    pr_states = ["OPEN"] if states == "open" else ["OPEN", "CLOSED", "MERGED"]
    issue_states = ["OPEN"] if states == "open" else ["OPEN", "CLOSED"]
    items: list[UpstreamActivityItem] = []

    pr_query = """
    query($owner: String!, $repo: String!, $states: [PullRequestState!], $after: String) {
      repository(owner: $owner, name: $repo) {
        pullRequests(states: $states, first: 100, after: $after, orderBy: {field: UPDATED_AT, direction: DESC}) {
          pageInfo { hasNextPage endCursor }
          nodes {
            number
            title
            url
            state
            headRefName
            body
            files(first: 100) { nodes { path } }
          }
        }
      }
    }
    """
    cursor: str | None = None
    pr_complete = False
    for _ in range(max_pages):
        res = _http_json(
            GITHUB_GRAPHQL_URL,
            token=token,
            payload={
                "query": pr_query,
                "variables": {"owner": owner, "repo": repo, "states": pr_states, "after": cursor},
            },
            timeout=timeout,
        )
        if not isinstance(res, dict) or res.get("errors"):
            raise RuntimeError(f"GitHub GraphQL PR query error: {res!r}")
        conn = res["data"]["repository"]["pullRequests"]
        for node in conn["nodes"]:
            if not node:
                continue
            files = tuple(
                f["path"] for f in (node.get("files") or {}).get("nodes", []) if f and f.get("path")
            )
            items.append(
                UpstreamActivityItem(
                    number=int(node["number"]),
                    kind="pr",
                    state=str(node["state"]).lower(),
                    title=str(node.get("title") or ""),
                    url=str(node.get("url") or ""),
                    files=files,
                    head_ref=str(node.get("headRefName") or ""),
                    body_excerpt=str(node.get("body") or "")[:2000],
                )
            )
        page_info = conn["pageInfo"]
        if not page_info.get("hasNextPage") or not page_info.get("endCursor"):
            pr_complete = True
            break
        cursor = str(page_info["endCursor"])
    if not pr_complete:
        raise RuntimeError(
            f"GitHub PR listing for {owner}/{repo} exceeded --github-max-pages={max_pages}; increase --github-max-pages"
        )

    issue_query = """
    query($owner: String!, $repo: String!, $states: [IssueState!], $after: String) {
      repository(owner: $owner, name: $repo) {
        issues(states: $states, first: 100, after: $after, orderBy: {field: UPDATED_AT, direction: DESC}) {
          pageInfo { hasNextPage endCursor }
          nodes {
            number
            title
            url
            state
            body
          }
        }
      }
    }
    """
    cursor = None
    issue_complete = False
    for _ in range(max_pages):
        res = _http_json(
            GITHUB_GRAPHQL_URL,
            token=token,
            payload={
                "query": issue_query,
                "variables": {"owner": owner, "repo": repo, "states": issue_states, "after": cursor},
            },
            timeout=timeout,
        )
        if not isinstance(res, dict) or res.get("errors"):
            raise RuntimeError(f"GitHub GraphQL issue query error: {res!r}")
        conn = res["data"]["repository"]["issues"]
        for node in conn["nodes"]:
            if not node:
                continue
            items.append(
                UpstreamActivityItem(
                    number=int(node["number"]),
                    kind="issue",
                    state=str(node["state"]).lower(),
                    title=str(node.get("title") or ""),
                    url=str(node.get("url") or ""),
                    body_excerpt=str(node.get("body") or "")[:2000],
                )
            )
        page_info = conn["pageInfo"]
        if not page_info.get("hasNextPage") or not page_info.get("endCursor"):
            issue_complete = True
            break
        cursor = str(page_info["endCursor"])
    if not issue_complete:
        raise RuntimeError(
            f"GitHub issue listing for {owner}/{repo} exceeded --github-max-pages={max_pages}; increase --github-max-pages"
        )

    return items


def _fetch_github_activity_rest(
    owner: str,
    repo: str,
    *,
    states: str,
    max_pages: int,
    timeout: int,
) -> list[UpstreamActivityItem]:
    state_param = "open" if states == "open" else "all"
    items: list[UpstreamActivityItem] = []
    for page in range(1, max_pages + 1):
        url = (
            f"{GITHUB_API_BASE}/repos/{owner}/{repo}/issues"
            f"?state={state_param}&per_page=100&page={page}"
        )
        batch = _http_json(url, timeout=timeout)
        if not isinstance(batch, list) or not batch:
            break
        for node in batch:
            if not isinstance(node, dict):
                continue
            is_pr = "pull_request" in node
            items.append(
                UpstreamActivityItem(
                    number=int(node["number"]),
                    kind="pr" if is_pr else "issue",
                    state=str(node.get("state") or "").lower(),
                    title=str(node.get("title") or ""),
                    url=str(node.get("html_url") or ""),
                    body_excerpt=str(node.get("body") or "")[:2000],
                )
            )
        if len(batch) < 100:
            break
    return items


def save_github_activity(path: pathlib.Path, items: list[UpstreamActivityItem], *, repo: str | None = None) -> None:
    payload = {
        "repo": repo,
        "items": [dataclasses.asdict(item) for item in items],
    }
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def load_github_activity(path: pathlib.Path) -> list[UpstreamActivityItem]:
    raw = json.loads(path.read_text(encoding="utf-8"))
    raw_items = raw["items"] if isinstance(raw, dict) and "items" in raw else raw
    items: list[UpstreamActivityItem] = []
    for entry in raw_items:
        items.append(
            UpstreamActivityItem(
                number=int(entry["number"]),
                kind=str(entry["kind"]),
                state=str(entry.get("state") or "open").lower(),
                title=str(entry.get("title") or ""),
                url=str(entry.get("url") or ""),
                files=tuple(entry.get("files") or ()),
                head_ref=str(entry.get("head_ref") or ""),
                body_excerpt=str(entry.get("body_excerpt") or ""),
            )
        )
    return items


def _record_match_rules(
    rec: ConjectureRecord,
) -> tuple[set[str], list[tuple[str, re.Pattern[str]]]]:
    """Build anchor tokens and exact boundary regexes for matching a record to GitHub items."""
    anchors: set[str] = set()
    rules: list[tuple[str, re.Pattern[str]]] = []

    rel_no_ext = rec.path[:-5] if rec.path.endswith(".lean") else rec.path
    sub_path = rel_no_ext[len("FormalConjectures/") :] if rel_no_ext.startswith("FormalConjectures/") else rel_no_ext
    stem = pathlib.PurePosixPath(rec.path).stem

    # 1. Exact path / subpath mentions (e.g., FormalConjectures/OEIS/251758.lean or OEIS/251758).
    # Anchor on filename stem tokens (always present in any subpath match, avoiding directory fanout).
    stem_tokens = TOKEN_RE.findall(stem.lower())
    if stem_tokens:
        anchors.add(max(stem_tokens, key=len))
    else:
        anchors.update(TOKEN_RE.findall(sub_path.lower()))
    rules.append(
        (
            "path_mention",
            re.compile(
                rf"(?<![A-Za-z0-9_]){re.escape(sub_path)}(?:\.lean)?(?![A-Za-z0-9_])",
                re.IGNORECASE,
            ),
        )
    )

    # 2. Domain-specific canonical problem IDs.
    if rec.source == "OEIS" and stem.isdigit():
        num_int = int(stem)
        padded = f"a{num_int:06d}"
        plain = f"a{num_int}"
        anchors.update({padded, plain, stem, str(num_int)})
        rules.append(
            (
                "problem_id",
                re.compile(
                    rf"(?:(?<![A-Za-z0-9])a0*{num_int}(?!\d)"
                    rf"|(?<![A-Za-z0-9])oeis[\s/_#:-]*a?0*{num_int}(?!\d))",
                    re.IGNORECASE,
                ),
            )
        )
    elif rec.source == "ErdosProblems" and stem.isdigit():
        num_int = int(stem)
        anchors.update({stem, str(num_int), f"erdos{num_int}"})
        rules.append(
            (
                "problem_id",
                re.compile(
                    rf"(?<![A-Za-z0-9])erd[oőö]s(?:[\s_-]+problems?)?[\s/_#:-]*{num_int}(?!\d)",
                    re.IGNORECASE,
                ),
            )
        )
    elif rec.source == "Arxiv" and re.fullmatch(r"\d{4}\.\d{4,5}", stem):
        for tok in TOKEN_RE.findall(stem):
            anchors.add(tok)
        rules.append(
            (
                "problem_id",
                re.compile(rf"(?<!\d){re.escape(stem)}(?!\d)", re.IGNORECASE),
            )
        )

    # 3. Qualified declaration name and specific top-level namespace.
    decl = rec.declaration
    if "<" not in decl and len(decl) >= 8:
        clean_decl = decl.replace("«", "").replace("»", "")
        decl_tokens = [
            tok for tok in TOKEN_RE.findall(clean_decl.lower())
            if len(tok) >= 3 and tok not in GENERIC_NAMESPACES
        ]
        if decl_tokens:
            anchors.add(max(decl_tokens, key=len))
        rules.append(
            (
                "declaration",
                re.compile(
                    rf"(?<![A-Za-z0-9_.]){re.escape(decl)}(?![A-Za-z0-9_])",
                ),
            )
        )
        top_ns = _split_lean_name(decl)[0].strip("«»")
        if len(top_ns) >= 6 and top_ns.lower() not in GENERIC_NAMESPACES:
            ns_tokens = TOKEN_RE.findall(top_ns.lower())
            if ns_tokens:
                anchors.add(max(ns_tokens, key=len))
            rules.append(
                (
                    "namespace",
                    re.compile(
                        rf"(?<![A-Za-z0-9_]){re.escape(top_ns)}(?![A-Za-z0-9_])",
                    ),
                )
            )

    return anchors, rules


def attach_upstream_activity(
    records: list[ConjectureRecord],
    activity_items: list[UpstreamActivityItem],
) -> list[ConjectureRecord]:
    """Attach matching upstream PRs and issues to each ConjectureRecord."""
    by_file: dict[str, list[int]] = defaultdict(list)
    by_token: dict[str, set[int]] = defaultdict(set)
    item_texts: list[str] = []

    for idx, item in enumerate(activity_items):
        for fpath in item.files:
            by_file[fpath].append(idx)
        combined = f"{item.title}\n{item.head_ref}\n{item.body_excerpt}"
        item_texts.append(combined)
        for tok in set(TOKEN_RE.findall(combined.lower())):
            by_token[tok].add(idx)

    enriched: list[ConjectureRecord] = []
    for rec in records:
        anchors, rules = _record_match_rules(rec)
        reasons_by_idx: dict[int, list[str]] = defaultdict(list)

        for idx in by_file.get(rec.path, ()):
            reasons_by_idx[idx].append("file_path")

        candidate_indices: set[int] = set()
        for tok in anchors:
            candidate_indices.update(by_token.get(tok, ()))

        for idx in candidate_indices:
            text = item_texts[idx]
            for label, pat in rules:
                if pat.search(text):
                    if label not in reasons_by_idx[idx]:
                        reasons_by_idx[idx].append(label)

        prs: list[UpstreamMatch] = []
        issues: list[UpstreamMatch] = []
        for idx, reasons in reasons_by_idx.items():
            item = activity_items[idx]
            match = UpstreamMatch(
                number=item.number,
                state=item.state,
                title=item.title,
                url=item.url,
                matched_by=tuple(reasons),
            )
            if item.kind == "pr":
                prs.append(match)
            else:
                issues.append(match)

        prs.sort(key=lambda m: m.number)
        issues.sort(key=lambda m: m.number)
        enriched.append(
            dataclasses.replace(
                rec,
                upstream_prs=tuple(prs),
                upstream_issues=tuple(issues),
            )
        )
    return enriched


def _sanitize_remote_url(raw_url: str) -> str | None:
    url = raw_url.strip()
    if not url:
        return None
    if url.startswith(("http://", "https://", "ssh://")):
        parts = urlsplit(url)
        host = parts.hostname or ""
        if not host:
            return None
        netloc = f"{host}:{parts.port}" if parts.port else host
        return urlunsplit((parts.scheme, netloc, parts.path, "", ""))
    if url.startswith("git@"):
        return url
    return None


def detect_git_provenance(repo_root: pathlib.Path) -> tuple[str | None, str | None]:
    """Detect sanitized upstream remote URL and HEAD commit SHA from a git checkout."""
    def _run_git(*git_args: str) -> str | None:
        try:
            proc = subprocess.run(
                ["git", "-C", str(repo_root), *git_args],
                capture_output=True,
                text=True,
                timeout=10,
                check=False,
            )
        except OSError:
            return None
        if proc.returncode != 0:
            return None
        out = proc.stdout.strip()
        return out or None

    commit = _run_git("rev-parse", "HEAD")
    raw_remote = _run_git("remote", "get-url", "origin")
    repo = _sanitize_remote_url(raw_remote) if raw_remote else None
    return repo, commit


def _mask_comments_preserve_lines(text: str) -> str:
    """Replace Lean comments with spaces while keeping newlines and string contents."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(ch)
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_string = False
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def _qualify(scopes: list[tuple[str, list[str]]], name: str) -> str:
    if name.startswith("_root_."):
        return name[len("_root_.") :]
    prefix: list[str] = []
    for kind, parts in scopes:
        if kind == "namespace":
            prefix.extend(parts)
    return ".".join(prefix) + "." + name if prefix else name


def _extract_attr_blocks(lines: list[str]) -> dict[int, tuple[int, str]]:
    """Map start line index (0-based) of each `@[...]` block to `(end_line_idx, body)`."""
    blocks: dict[int, tuple[int, str]] = {}
    i = 0
    total = len(lines)
    while i < total:
        line = lines[i]
        pos = line.find("@[")
        if pos == -1:
            i += 1
            continue
        start_line = i
        buf: list[str] = []
        depth = 0
        in_str = False
        j = pos
        cur_line = i
        found_end = False

        while cur_line < total and not found_end:
            s = lines[cur_line]
            while j < len(s):
                ch = s[j]
                if in_str:
                    buf.append(ch)
                    if ch == "\\" and j + 1 < len(s):
                        buf.append(s[j + 1])
                        j += 2
                        continue
                    if ch == '"':
                        in_str = False
                    j += 1
                    continue
                if ch == '"':
                    in_str = True
                    buf.append(ch)
                elif ch == "[":
                    depth += 1
                    if depth > 1:
                        buf.append(ch)
                elif ch == "]":
                    depth -= 1
                    if depth == 0:
                        found_end = True
                        break
                    buf.append(ch)
                elif depth >= 1:
                    buf.append(ch)
                j += 1
            if not found_end:
                buf.append(" ")
                cur_line += 1
                j = 0

        if found_end:
            blocks[start_line] = (cur_line, "".join(buf))
            i = cur_line + 1
        else:
            i += 1
    return blocks


def _parse_category_block(body: str) -> tuple[str, bool, tuple[int, ...]] | None:
    m_cat = CATEGORY_RE.search(body)
    if not m_cat:
        return None
    category = " ".join(m_cat.group(1).split())
    is_question = bool(QUESTION_RE.search(body))
    ams: list[int] = []
    for m_ams in AMS_RE.finditer(body):
        for tok in m_ams.group(1).split():
            val = int(tok)
            if val not in ams:
                ams.append(val)
    return category, is_question, tuple(ams)


def _extract_decl_match(
    m_decl: re.Match[str],
    scopes: list[tuple[str, list[str]]],
    line_no: int,
) -> tuple[str, str]:
    kind = m_decl.group("kind") or m_decl.group("ex_kind") or m_decl.group("inst_kind")
    raw_name = m_decl.group("name") or m_decl.group("inst_name")
    if raw_name:
        return kind, _qualify(scopes, raw_name)
    return kind, _qualify(scopes, f"<{kind}:L{line_no}>")


def parse_conjecture_source(
    raw: str,
    *,
    rel_path: str,
    source_name: str,
) -> list[ConjectureRecord]:
    """Parse all `@[category ...]` declarations from Lean source text."""
    masked = _mask_comments_preserve_lines(raw)
    lines = masked.splitlines()
    attr_blocks = _extract_attr_blocks(lines)

    scopes: list[tuple[str, list[str]]] = []
    pending_meta: tuple[str, bool, tuple[int, ...]] | None = None
    pending_formal_proof: str | None = None
    records: list[tuple[int, ConjectureRecord]] = []
    boundary_lines: list[int] = []

    i = 0
    while i < len(lines):
        if i in attr_blocks:
            boundary_lines.append(i)
            end_idx, body = attr_blocks[i]
            parsed = _parse_category_block(body)
            if parsed is not None:
                pending_meta = parsed
            m_fp = FORMAL_PROOF_RE.search(body)
            if m_fp:
                pending_formal_proof = m_fp.group(1).strip() or None
            # Also handle section attributes such as `@[expose] public section`.
            m_sec = SECTION_RE.match(lines[end_idx])
            if m_sec:
                sec_name = m_sec.group(1)
                scopes.append(("section", _split_lean_name(sec_name) if sec_name else []))
                pending_meta = None
                pending_formal_proof = None
            else:
                m_decl_inline = DECL_RE.match(lines[end_idx])
                if m_decl_inline:
                    if pending_meta is not None:
                        category, is_question, ams = pending_meta
                        formal_proof = pending_formal_proof
                        pending_meta = None
                        pending_formal_proof = None
                        kind, qualified = _extract_decl_match(m_decl_inline, scopes, end_idx + 1)
                        rec = ConjectureRecord(
                            source=source_name,
                            path=rel_path,
                            line=end_idx + 1,
                            declaration=qualified,
                            kind=kind,
                            category=category,
                            is_question=is_question,
                            ams=ams,
                            has_sorry=False,
                            formal_proof=formal_proof,
                        )
                        records.append((end_idx, rec))
                    else:
                        pending_formal_proof = None
                elif TOP_BOUNDARY_RE.match(lines[end_idx]):
                    pending_meta = None
                    pending_formal_proof = None
            i = end_idx + 1
            continue

        line = lines[i]
        is_top_boundary = bool(TOP_BOUNDARY_RE.match(line))
        if is_top_boundary:
            boundary_lines.append(i)

        m_ns = NAMESPACE_RE.match(line)
        if m_ns:
            scopes.append(("namespace", _split_lean_name(m_ns.group(1))))
            pending_meta = None
            pending_formal_proof = None
            i += 1
            continue

        m_sec = SECTION_RE.match(line)
        if m_sec:
            sec_name = m_sec.group(1)
            scopes.append(("section", _split_lean_name(sec_name) if sec_name else []))
            pending_meta = None
            pending_formal_proof = None
            i += 1
            continue

        m_end = END_RE.match(line)
        if m_end:
            end_name = m_end.group(1)
            if scopes:
                if not end_name:
                    scopes.pop()
                else:
                    target = _split_lean_name(end_name)
                    for idx in range(len(scopes) - 1, -1, -1):
                        if scopes[idx][1] == target:
                            del scopes[idx:]
                            break
            pending_meta = None
            pending_formal_proof = None
            i += 1
            continue

        m_decl = DECL_RE.match(line)
        if m_decl:
            if pending_meta is not None:
                category, is_question, ams = pending_meta
                formal_proof = pending_formal_proof
                pending_meta = None
                pending_formal_proof = None
                kind, qualified = _extract_decl_match(m_decl, scopes, i + 1)
                rec = ConjectureRecord(
                    source=source_name,
                    path=rel_path,
                    line=i + 1,
                    declaration=qualified,
                    kind=kind,
                    category=category,
                    is_question=is_question,
                    ams=ams,
                    has_sorry=False,
                    formal_proof=formal_proof,
                )
                records.append((i, rec))
            else:
                pending_formal_proof = None
        elif is_top_boundary:
            pending_meta = None
            pending_formal_proof = None

        i += 1

    # Bound each declaration body by the next top-level declaration, attribute block, or scope end.
    finalized: list[ConjectureRecord] = []
    sorry_re = re.compile(r"\bsorry\b")
    for start_line, rec in records:
        end_line = next((b for b in boundary_lines if b > start_line), len(lines))
        body_text = "\n".join(lines[start_line:end_line])
        has_sorry = bool(sorry_re.search(body_text))
        finalized.append(dataclasses.replace(rec, has_sorry=has_sorry))

    return finalized


def parse_conjecture_file(
    file_path: pathlib.Path,
    *,
    rel_path: str,
    source_name: str,
) -> list[ConjectureRecord]:
    """Parse all `@[category ...]` declarations in a single Lean file."""
    raw = file_path.read_text(encoding="utf-8", errors="replace")
    return parse_conjecture_source(raw, rel_path=rel_path, source_name=source_name)


def _is_git_tree_dirty(repo_root: pathlib.Path) -> bool:
    try:
        proc = subprocess.run(
            ["git", "-C", str(repo_root), "status", "--porcelain", "--", "FormalConjectures"],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
    except OSError:
        return True
    return proc.returncode != 0 or bool(proc.stdout.strip())


def _read_git_tree_lean_files(repo_root: pathlib.Path, commit: str) -> list[tuple[str, str]]:
    """Read `(rel_path, text)` for every `.lean` file under `FormalConjectures/` in `commit`."""
    ls_proc = subprocess.run(
        ["git", "-C", str(repo_root), "ls-tree", "-r", "-z", "--name-only", commit, "--", "FormalConjectures"],
        capture_output=True,
        timeout=30,
        check=False,
    )
    if ls_proc.returncode != 0:
        raise FileNotFoundError(
            f"FormalConjectures tree not found at commit {commit} in {repo_root}"
        )
    rel_paths = sorted(
        p.decode("utf-8", errors="replace")
        for p in ls_proc.stdout.split(b"\0")
        if p and p.endswith(b".lean")
    )
    if not rel_paths:
        return []

    batch_input = "".join(f"{commit}:{rel}\n" for rel in rel_paths).encode("utf-8")
    cat_proc = subprocess.run(
        ["git", "-C", str(repo_root), "cat-file", "--batch"],
        input=batch_input,
        capture_output=True,
        timeout=60,
        check=True,
    )
    buf = cat_proc.stdout
    pos = 0
    files: list[tuple[str, str]] = []
    for rel in rel_paths:
        nl = buf.index(b"\n", pos)
        header = buf[pos:nl].decode("utf-8", errors="replace")
        pos = nl + 1
        parts = header.split()
        if len(parts) >= 3 and parts[1] == "blob":
            size = int(parts[2])
            content = buf[pos : pos + size].decode("utf-8", errors="replace")
            pos += size + 1  # trailing newline emitted by git cat-file --batch
            files.append((rel, content))
    return files


def index_repository(
    repo_root: pathlib.Path,
    *,
    category: str | None = "research open",
    source: str | None = None,
    ams_code: int | None = None,
    questions_only: bool = False,
    source_repo: str | None = None,
    source_commit: str | None = None,
    working_tree: bool = False,
) -> list[ConjectureRecord]:
    """Scan `<repo_root>/FormalConjectures` and return matching records.

    When `repo_root` is a git checkout with a detected HEAD commit and `working_tree`
    is False, reads files directly from that commit's git tree so `source_commit`
    always matches the indexed text. When `working_tree` is True and uncommitted
    changes exist under `FormalConjectures/`, `source_commit` is omitted unless
    explicitly overridden.
    """
    detected_repo, detected_commit = detect_git_provenance(repo_root)
    if source_repo is not None:
        resolved_repo = _sanitize_remote_url(source_repo)
    else:
        resolved_repo = detected_repo

    use_git_tree = (not working_tree) and (detected_commit is not None)
    if use_git_tree:
        assert detected_commit is not None
        resolved_commit = source_commit if source_commit is not None else detected_commit
        entries = _read_git_tree_lean_files(repo_root, resolved_commit)
    else:
        conjectures_dir = repo_root / "FormalConjectures"
        if not conjectures_dir.is_dir():
            raise FileNotFoundError(f"FormalConjectures directory not found under {repo_root}")
        if source_commit is not None:
            resolved_commit = source_commit
        elif detected_commit is not None and not _is_git_tree_dirty(repo_root):
            resolved_commit = detected_commit
        else:
            resolved_commit = None
        entries = [
            (
                path.relative_to(repo_root).as_posix(),
                path.read_text(encoding="utf-8", errors="replace"),
            )
            for path in sorted(conjectures_dir.rglob("*.lean"))
        ]

    all_records: list[ConjectureRecord] = []
    for rel, raw in entries:
        sub_parts = pathlib.PurePosixPath(rel).parts[1:]
        src = sub_parts[0] if len(sub_parts) > 1 else "Root"
        if source and src != source:
            continue
        for rec in parse_conjecture_source(raw, rel_path=rel, source_name=src):
            if category and category != "all" and rec.category != category:
                continue
            if ams_code is not None and ams_code not in rec.ams:
                continue
            if questions_only and not rec.is_question:
                continue
            all_records.append(
                dataclasses.replace(
                    rec,
                    source_repo=resolved_repo,
                    source_commit=resolved_commit,
                )
            )

    all_records.sort(key=lambda r: (r.path, r.line))
    return all_records


def summarize(records: list[ConjectureRecord]) -> dict[str, object]:
    by_category = Counter(r.category for r in records)
    by_source = Counter(r.source for r in records)
    by_ams = Counter(code for r in records for code in r.ams)
    unique_files = len({r.path for r in records})
    repos = sorted({r.source_repo for r in records if r.source_repo})
    commits = sorted({r.source_commit for r in records if r.source_commit})
    summary: dict[str, object] = {
        "statements": len(records),
        "files": unique_files,
        "questions": sum(1 for r in records if r.is_question),
        "with_sorry": sum(1 for r in records if r.has_sorry),
        "by_category": dict(by_category.most_common()),
        "by_source": dict(by_source.most_common()),
        "top_ams": {str(k): v for k, v in by_ams.most_common(20)},
    }
    if len(repos) == 1:
        summary["source_repo"] = repos[0]
    if len(commits) == 1:
        summary["source_commit"] = commits[0]
    checked_records = [r for r in records if r.upstream_prs is not None or r.upstream_issues is not None]
    if checked_records:
        with_pr = sum(1 for r in checked_records if r.upstream_prs)
        with_issue = sum(1 for r in checked_records if r.upstream_issues)
        with_any = sum(1 for r in checked_records if r.upstream_prs or r.upstream_issues)
        summary["with_upstream_pr"] = with_pr
        summary["with_upstream_issue"] = with_issue
        summary["with_upstream_activity"] = with_any
        summary["untouched_upstream"] = len(checked_records) - with_any
    return summary


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Extract structured problem records from a Formal Conjectures checkout."
    )
    parser.add_argument(
        "--root",
        required=True,
        type=pathlib.Path,
        help="Path to the local formal-conjectures checkout.",
    )
    parser.add_argument(
        "--category",
        default="research open",
        help="Filter by category value, or 'all' for every tagged statement (default: 'research open').",
    )
    parser.add_argument("--source", help="Filter by top-level source directory (for example ErdosProblems).")
    parser.add_argument("--ams", type=int, help="Filter by AMS 2020 two-digit subject code.")
    parser.add_argument("--questions-only", action="store_true", help="Keep only statements tagged `question`.")
    parser.add_argument("--source-repo", help="Override upstream repository URL stored in records.")
    parser.add_argument("--source-commit", help="Override upstream commit SHA stored in records.")
    parser.add_argument(
        "--working-tree",
        action="store_true",
        help="Read files from the working tree instead of git HEAD (omits source_commit when dirty).",
    )
    parser.add_argument(
        "--check-github",
        action="store_true",
        help="Fetch upstream GitHub PRs and issues and attach matching items to each record.",
    )
    parser.add_argument(
        "--github-repo",
        help="Override GitHub owner/repo for --check-github (default: inferred from source_repo).",
    )
    parser.add_argument(
        "--github-states",
        choices=("open", "all"),
        default="open",
        help="GitHub PR/issue states to fetch with --check-github (default: open).",
    )
    parser.add_argument(
        "--github-max-pages",
        type=int,
        default=50,
        help="Maximum 100-item pages to fetch per query with --check-github (default: 50).",
    )
    parser.add_argument(
        "--github-activity-json",
        type=pathlib.Path,
        help="Load cached GitHub PR/issue activity JSON offline instead of querying GitHub.",
    )
    parser.add_argument(
        "--save-github-activity",
        type=pathlib.Path,
        help="Save fetched GitHub PR/issue activity JSON to this file for offline reuse.",
    )
    parser.add_argument(
        "--only-untouched",
        action="store_true",
        help="Keep only records with zero matched upstream PRs and zero matched upstream issues.",
    )
    parser.add_argument("--summary", action="store_true", help="Print JSON summary counts instead of JSONL.")
    parser.add_argument("--output", type=pathlib.Path, help="Write output to this file instead of stdout.")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    if args.only_untouched and not (args.check_github or args.github_activity_json):
        sys.stderr.write("--only-untouched requires --check-github or --github-activity-json\n")
        return 2
    if args.save_github_activity and not args.check_github:
        sys.stderr.write("--save-github-activity requires --check-github\n")
        return 2

    records = index_repository(
        args.root,
        category=args.category,
        source=args.source,
        ams_code=args.ams,
        questions_only=args.questions_only,
        source_repo=args.source_repo,
        source_commit=args.source_commit,
        working_tree=args.working_tree,
    )

    if args.github_activity_json is not None:
        activity_items = load_github_activity(args.github_activity_json)
        records = attach_upstream_activity(records, activity_items)
    elif args.check_github:
        repo_hint = args.github_repo
        if not repo_hint:
            repo_hint = next((r.source_repo for r in records if r.source_repo), None)
        if not repo_hint:
            detected_repo, _ = detect_git_provenance(args.root)
            repo_hint = detected_repo
        owner_repo = _parse_github_owner_repo(repo_hint)
        if owner_repo is None:
            sys.stderr.write(
                "Could not determine GitHub owner/repo; pass --github-repo OWNER/REPO\n"
            )
            return 2
        owner, repo = owner_repo
        activity_items = fetch_github_activity(
            owner,
            repo,
            states=args.github_states,
            max_pages=args.github_max_pages,
        )
        if args.save_github_activity is not None:
            save_github_activity(args.save_github_activity, activity_items, repo=f"{owner}/{repo}")
        records = attach_upstream_activity(records, activity_items)

    if args.only_untouched:
        records = [r for r in records if not r.upstream_prs and not r.upstream_issues]

    if args.summary:
        text = json.dumps(summarize(records), indent=2) + "\n"
    else:
        text = "".join(json.dumps(dataclasses.asdict(r), ensure_ascii=False) + "\n" for r in records)

    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8")
    else:
        try:
            sys.stdout.write(text)
            sys.stdout.flush()
        except BrokenPipeError:
            return 0
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
