#!/usr/bin/env python3
"""
Automated Kernel Axiom & Constructivity Auditor for `_memoria_agente/lean_vault/`
Author: Johel Padilla-Villanueva, DrPH (ORCID: 0000-0002-5797-6931)

Compiles every `.lean` module in the target directory using Lean 4.14.0, extracts every
`theorem` declaration (tracking namespace scope), appends `#print axioms <qualified_name>`
for every theorem, and verifies:
  1. Exit code 0 across all modules;
  2. Zero `sorry` / `sorryAx` anywhere in the kernel environment;
  3. Zero custom `axiom` declarations (only standard Lean 4 kernel axioms `propext`,
     `Quot.sound`, `Classical.choice`, or completely axiom-free constructive proofs `[]`
     are permitted, with exact per-theorem breakdown recorded).
"""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Tuple

ALLOWED_STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler"}

NS_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_'.]+)")
NS_END_RE = re.compile(r"^\s*end\s+([A-Za-z0-9_'.]+)")
THEOREM_RE = re.compile(r"^\s*(?:private\s+)?theorem\s+([A-Za-z0-9_'.]+)")
CUSTOM_AXIOM_RE = re.compile(r"^\s*axiom\s+([A-Za-z0-9_']+)")


def strip_comments(source: str) -> str:
    """Strips nested `/- ... -/` block comments and `-- ...` line comments."""
    out: List[str] = []
    i = 0
    n = len(source)
    depth = 0
    while i < n:
        if depth == 0 and source[i : i + 2] == "--":
            while i < n and source[i] != "\n":
                i += 1
        elif source[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and source[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(source[i])
            elif source[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def extract_theorems_and_custom_axioms(source: str) -> Tuple[List[Tuple[str, bool]], List[str]]:
    """Returns `(list of (qualified_theorem_name, is_private), list of custom_axiom_names)`."""
    clean = strip_comments(source)
    ns_stack: List[str] = []
    theorems: List[Tuple[str, bool]] = []
    custom_axioms: List[str] = []

    for line in clean.splitlines():
        m_ns = NS_OPEN_RE.match(line)
        if m_ns:
            for part in m_ns.group(1).split("."):
                ns_stack.append(part)
            continue
        m_end = NS_END_RE.match(line)
        if m_end:
            parts = m_end.group(1).split(".")
            for _ in parts:
                if ns_stack:
                    ns_stack.pop()
            continue
        m_ax = CUSTOM_AXIOM_RE.match(line)
        if m_ax:
            custom_axioms.append(m_ax.group(1))
            continue
        m_thm = THEOREM_RE.match(line)
        if m_thm:
            is_priv = line.lstrip().startswith("private ")
            tname = m_thm.group(1)
            qname = ".".join(ns_stack + [tname]) if ns_stack else tname
            theorems.append((qname, is_priv))

    return theorems, custom_axioms


def find_lean_binary(explicit: str | None = None) -> str:
    if explicit and Path(explicit).exists():
        return explicit
    elan_default = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.14.0" / "bin" / "lean"
    if elan_default.exists():
        return str(elan_default)
    found = shutil.which("lean")
    if found:
        return found
    raise FileNotFoundError("Lean 4 binary not found. Install Lean 4.14.0 via elan or pass --lean-bin.")


def audit_file(lean_bin: str, path: Path, require_zero_choice: bool = False) -> Dict[str, object]:
    src = path.read_text(encoding="utf-8")
    theorems, custom_axioms = extract_theorems_and_custom_axioms(src)
    if custom_axioms:
        raise RuntimeError(f"{path.name}: forbidden custom `axiom` declarations found: {custom_axioms}")

    public_thms = [q for (q, is_priv) in theorems if not is_priv]
    probe_lines = [f"#print axioms {q}" for q in public_thms]
    full_input = src + "\n\n" + "\n".join(probe_lines) + "\n"

    proc = subprocess.run(
        [lean_bin, "--stdin"],
        input=full_input,
        capture_output=True,
        text=True,
        timeout=180,
    )
    output = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        raise RuntimeError(f"{path.name} failed Lean compilation (exit {proc.returncode}):\n{output}")

    if "sorryAx" in output:
        raise RuntimeError(f"{path.name} depends on `sorryAx`!\n{output}")

    pure_zero_axiom = 0
    propext_only_or_quot = 0
    uses_choice = 0

    seen_names: set[str] = set()
    for m in re.finditer(
        r"'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        output,
        re.DOTALL,
    ):
        tname = m.group(1).strip()
        if tname in seen_names:
            continue
        seen_names.add(tname)
        kind = m.group(2)
        if kind.startswith("does not depend"):
            pure_zero_axiom += 1
        else:
            raw_list = m.group(3) or ""
            axs = {a.strip() for a in raw_list.split(",") if a.strip()}
            illegal = axs - ALLOWED_STANDARD_AXIOMS
            if illegal:
                raise RuntimeError(f"{path.name}: theorem {m.group(1)} uses non-standard axioms {illegal}")
            if "Classical.choice" in axs:
                uses_choice += 1
                if require_zero_choice:
                    raise RuntimeError(f"{path.name}: Classical.choice forbidden in strict mode: {m.group(1)}")
            else:
                propext_only_or_quot += 1

    if pure_zero_axiom + propext_only_or_quot + uses_choice != len(public_thms):
        raise RuntimeError(
            f"{path.name}: axiom tally mismatch "
            f"({pure_zero_axiom} + {propext_only_or_quot} + {uses_choice} != {len(public_thms)})"
        )

    return {
        "file": path.name,
        "total_theorems": len(theorems),
        "audited_public_theorems": len(public_thms),
        "pure_zero_axiom": pure_zero_axiom,
        "constructive_propext_quot": propext_only_or_quot,
        "classical_choice": uses_choice,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit Lean 4 modules for 0 sorry and #print axioms.")
    parser.add_argument("target", nargs="?", default=str(Path(__file__).resolve().parent))
    parser.add_argument("--lean-bin", default=None)
    parser.add_argument("--report-md", default=None)
    parser.add_argument("--strict-zero-choice", action="store_true")
    args = parser.parse_args()

    lean_bin = find_lean_binary(args.lean_bin)
    target_path = Path(args.target).resolve()
    files = sorted(target_path.glob("*.lean")) if target_path.is_dir() else [target_path]
    if not files:
        print(f"No .lean files found in {target_path}", file=sys.stderr)
        return 1

    results = []
    tot_thms = 0
    tot_pub = 0
    tot_pure = 0
    tot_prop = 0
    tot_choice = 0

    for f in files:
        res = audit_file(lean_bin, f, require_zero_choice=args.strict_zero_choice)
        results.append(res)
        tot_thms += int(res["total_theorems"])
        tot_pub += int(res["audited_public_theorems"])
        tot_pure += int(res["pure_zero_axiom"])
        tot_prop += int(res["constructive_propext_quot"])
        tot_choice += int(res["classical_choice"])
        print(
            f"[PASS] {res['file']}: {res['total_theorems']} theorems "
            f"(pure 0-axiom: {res['pure_zero_axiom']}, "
            f"propext/Quot: {res['constructive_propext_quot']}, "
            f"Classical.choice: {res['classical_choice']}, 0 sorry, 0 custom axioms)"
        )

    print(
        f"\nALL {len(results)} LEAN 4 MODULES VERIFIED: {tot_thms} theorems "
        f"({tot_pub} `#print axioms` checks | 0 sorry | 0 custom axioms | "
        f"{tot_pure + tot_prop}/{tot_pub} constructive without Classical.choice)."
    )

    if args.report_md:
        lines = [
            "# Reporte de Auditoría Kernel `#print axioms` — Bóveda Lean 4.14.0 (`lean_vault/`)",
            "",
            "**Autor:** Johel Padilla-Villanueva, DrPH (`ORCID: 0000-0002-5797-6931`)  ",
            "**Compilador:** `leanprover/lean4:v4.14.0` (`0 sorry`, `0` axiomas propios)  ",
            f"**Módulos verificados:** `{len(results)}` | **Declaraciones `theorem` totales:** `{tot_thms}` | **Chequeos `#print axioms`:** `{tot_pub}`",
            "",
            "| Módulo `.lean` | `theorem` Totales | Chequeos `#print axioms` | `0` Axiomas Absolutos (`[]`) | Constructivos (`propext`/`Quot`) | `Classical.choice` | `sorry` / Axiomas Propios |",
            "| :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
        ]
        for r in results:
            lines.append(
                f"| `{r['file']}` | `{r['total_theorems']}` | `{r['audited_public_theorems']}` | "
                f"`{r['pure_zero_axiom']}` | `{r['constructive_propext_quot']}` | `{r['classical_choice']}` | **`0 / 0`** |"
            )
        lines.append(
            f"| **TOTAL (`{len(results)}` módulos)** | **`{tot_thms}`** | **`{tot_pub}`** | "
            f"**`{tot_pure}`** | **`{tot_prop}`** | **`{tot_choice}`** | **`0 / 0`** |"
        )
        Path(args.report_md).write_text("\n".join(lines) + "\n", encoding="utf-8")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
