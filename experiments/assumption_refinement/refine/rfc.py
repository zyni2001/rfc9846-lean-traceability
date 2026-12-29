"""RFC access: section parsing, sentence segmentation, and quotation checks."""
import re
from functools import lru_cache
from pathlib import Path

from .common import config

HEADING = re.compile(r"^(?:Appendix )?((?:\d+|[A-F])(?:\.\d+)*)\.\s{2,}(.*)")
KEYWORD = re.compile(
    r"\b(?:MUST(?: NOT)?|SHALL(?: NOT)?|SHOULD(?: NOT)?|MAY|REQUIRED|(?:NOT )?RECOMMENDED|OPTIONAL)\b")


@lru_cache
def lines():
    return tuple(Path(config()["rfc_path"]).read_text(encoding="utf-8-sig").splitlines())


@lru_cache
def sections():
    """Map section id to (title, first line number, text lines). Same 137 sections as trace.py."""
    out, key = {}, None
    for number, line in enumerate(lines(), 1):
        if line.strip() == "Contributors" and key == "F.10":
            break
        match = HEADING.match(line)
        if match:
            key = match[1]
            if key in out:
                raise ValueError("duplicate section " + key)
            out[key] = (match[2].strip(), number, [])
        elif key:
            out[key][2].append(line)
    if len(out) != 137:
        raise ValueError(f"expected 137 sections, found {len(out)}")
    return out


def text(key):
    title, _, body = sections()[key]
    kept = "\n".join(body).strip("\n")
    return f"{key}. {title}\n" + re.sub(r"\n{3,}", "\n\n", kept)


def flat(value):
    return " ".join(value.split())


def loose(value):
    """Normalize for quotation checks: case, whitespace, quotes, and line-break hyphens."""
    value = value.replace("\u2019", "'").replace("\u201c", '"').replace("\u201d", '"')
    value = re.sub(r"[\"'`*]", "", value.lower())
    value = re.sub(r"-\s+", "-", value)
    return re.sub(r"\s+", " ", value).strip(" .,;:")


@lru_cache
def loose_section(key):
    return loose(text(key))


@lru_cache
def loose_all():
    return " ".join(loose_section(k) for k in sections())


def quote_in(quote, keys=None):
    """True when each ellipsis-separated part of the quotation occurs in the RFC sections."""
    parts = [loose(p) for p in re.split(r"\.\.\.|\u2026|\[\.\.\.\]", quote)]
    parts = [p for p in parts if p]
    if not parts or max(map(len, parts)) < 12:
        return False
    bodies = [loose_all()] if keys is None else [loose_section(k) for k in keys]
    return any(all(p in body for p in parts) for body in bodies)


def sentences(key):
    """The segmentation used by the original trace.py ledger."""
    joined = flat(" ".join(sections()[key][2]))
    return re.split(r'(?<=[.!?])\s+(?=[A-Z0-9*"(\[])', joined) if joined else []


def url(key):
    kind = "appendix-" if key[0].isalpha() else "section-"
    return "https://www.rfc-editor.org/rfc/rfc9846.html#" + kind + key
