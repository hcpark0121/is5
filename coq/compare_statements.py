#!/usr/bin/env python3
"""Compare declarations in the original and port (normalize line endings only)."""

import difflib
from pathlib import Path
import re
import sys


DECLARATION = re.compile(r"\b(?:Theorem|Lemma|Inductive|Definition)\s+\w+")


def statements(path):
    source = path.read_text(encoding="utf-8")
    # Mask nested comments and strings, preserving source positions.
    masked = list(source)
    depth = 0
    quoted = False
    i = 0
    while i < len(source):
        pair = source[i:i + 2]
        if depth:
            if pair == "(*":
                depth += 1
                masked[i:i + 2] = "  "
                i += 2
            elif pair == "*)":
                depth -= 1
                masked[i:i + 2] = "  "
                i += 2
            else:
                masked[i] = " "
                i += 1
        elif quoted:
            masked[i] = " "
            if pair == '""':
                masked[i:i + 2] = "  "
                i += 2
            else:
                if source[i] == '"':
                    quoted = False
                i += 1
        elif pair == "(*":
            depth = 1
            masked[i:i + 2] = "  "
            i += 2
        elif source[i] == '"':
            quoted = True
            masked[i] = " "
            i += 1
        else:
            i += 1
    if depth or quoted:
        raise ValueError(f"{path}: Unclosed comment or string")
    visible = "".join(masked)
    result = []
    for match in DECLARATION.finditer(visible):
        # Dots in qualified names do not end statements.
        end = re.search(r"\.(?=\s|$)", visible[match.end():])
        if end is None:
            raise ValueError(f"{path}: Unterminated declaration: {match.group()}")
        result.append(source[match.start():match.end() + end.end()])
    return result


def main():
    target = Path(__file__).resolve().parent
    original = target.parent / "original" / "coq-2013"
    count = 0
    failures = 0
    paths = sorted(original.glob("*.v"))
    if not paths:
        raise ValueError(f"No original files found: {original}")
    for path in paths:
        current = target / path.name
        if not current.is_file():
            print(f"Missing: {current}", file=sys.stderr)
            failures += 1
            continue
        before, after = statements(path), statements(current)
        count += len(before)
        if before != after:
            failures += 1
            print("".join(difflib.unified_diff(
                "\n".join(before).splitlines(keepends=True),
                "\n".join(after).splitlines(keepends=True),
                fromfile=str(path), tofile=str(current))), file=sys.stderr)
    if failures:
        print(f"Declaration comparison failed: {failures} files", file=sys.stderr)
        return 1
    print(f"Declaration comparison passed: {len(paths)} files, {count} declarations (identical except for line endings)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
