"""Emit Lean proofs for the two exceptional first digits of a Wolstenholme prime.

Python supplies boundary states only. Lean's kernel verifies every interval,
its exact initial and final states, and the joins. Use a fresh output directory.
"""

import argparse
from dataclasses import dataclass
from pathlib import Path


@dataclass
class Interval:
    name: str
    start: int
    stop: int
    initial: tuple
    final: tuple


def pair(state):
    return f"({state[0]},{state[1]})"


def write_if_changed(path, text):
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def generate(p, out):
    e, f = (p-1)//2, p-1
    namespace = f"A089026P{p}"
    modules = []

    def scan(label, modulus, weight, exceptions, length, start=0, state=(0, 1)):
        test = exceptions is not None
        left, right = exceptions or (0, 0)
        parameters = f"{str(test).lower()} {modulus} {weight} {left} {right}"

        def statement(name, a, b, initial, final, proof):
            return (f"theorem {name} : Segment {parameters} {b-a} {a} "
                    f"{pair(initial)} {pair(final)} := {proof}\n")

        def join(items, lines, name):
            if len(items) == 1:
                return items[0]
            mid = len(items)//2
            lhs = join(items[:mid], lines, name + "L")
            rhs = join(items[mid:], lines, name + "R")
            lines.append(statement(name, lhs.start, rhs.stop, lhs.initial, rhs.final,
                                   (f"@segment_join {parameters} {lhs.stop-lhs.start} {rhs.stop-rhs.start} "
                                    f"{lhs.start} {pair(lhs.initial)} {pair(lhs.final)} {pair(rhs.final)} "
                                    f"{lhs.name} {rhs.name}")))
            return Interval(name, lhs.start, rhs.stop, lhs.initial, rhs.final)

        groups = []
        for group, group_start in enumerate(range(start, start+length, 65536)):
            stem = f"{namespace}{label}{group}"
            module = stem
            lines = ["import A089026TwoDigit\n", f"namespace {stem}\n", "open A089026TwoDigit\n",
                     "set_option maxRecDepth 24000\nset_option maxHeartbeats 2400000\n"]
            leaves = []
            for a in range(group_start, min(group_start+65536, start+length), 2048):
                b = min(a+2048, start+length)
                initial = state
                num, den = state
                for k in range(a+1, b+1):
                    square = k*k
                    num, den = (num*square+weight*den) % modulus, den*square % modulus
                    if test and num == 0 and k not in (left, right):
                        raise ValueError(f"Unexpected zero at {k}, {label}, p={p}")
                state = num, den
                name = f"chunk{len(leaves)}"
                leaves.append(Interval(name, a, b, initial, state))
                lines.append(statement(name, a, b, initial, state, "by decide +kernel"))
            joined = join(leaves, lines, "group")
            lines.append(f"end {stem}\n")
            write_if_changed(out / f"{module}.lean", "\n".join(lines))
            modules.append(module)
            joined.name = f"{stem}.{joined.name}"
            groups.append(joined)
        return join(groups, main_proofs, label.lower()), state

    main_proofs = []
    block0, _ = scan("BlockZero", p**4, p**2, None, p-1)
    block1, _ = scan("BlockOne", p**4, p**2, None, p-1, p)
    if block0.final[0] or block1.final[0]:
        raise ValueError("The complete blocks do not vanish")
    roots, _ = scan("Roots", p**2, 1, (e, f), p-1)
    cubes, _ = scan("Cubes", p**3, 1, (0, 0), p-1)
    seed1, middle = scan("SeedFirst", p**4, 1, None, e)
    seed2, end = scan("SeedRest", p**4, 1, None, f-e, e, middle)
    child1, _ = scan("FirstChildren", p**4, p**2, (0, 0), p-1, e*p, middle)
    child2, _ = scan("LastChildren", p**4, p**2, (0, 0), p-1, f*p, end)

    main_proofs.append(f"""
/-- Exclude p³ from every positive reciprocal-square numerator for p={p}. -/
theorem no_cube_{p} (m : ℕ) (hm : 0 < m) :
    ¬ {p}^3 ∣ OMA.S_oeis_a089026.wolstenholme m := by
  apply no_cube_of_two_roots (P := {p}) (by norm_num) {e} {f} _ _ _ _ _ _ m hm
  · exact congrArg Prod.fst {block0.name}.1
  · exact congrArg Prod.fst {block1.name}.1
  · exact {roots.name}.2.resolve_left (by decide)
  · exact {cubes.name}.2.resolve_left (by decide)
  · change passes {p**4} {p**2} 0 0 {f} {e*p} (sweep {p**4} 1 {e} 0 (0,1)) = true
    rw [{seed1.name}.1]
    exact {child1.name}.2.resolve_left (by decide)
  · have seed : sweep {p**4} 1 {f} 0 (0,1) = {pair(end)} :=
      @sweep_join {p**4} 1 0 {e} {f-e} (0,1) {pair(middle)} {pair(end)} {seed1.name}.1 {seed2.name}.1
    change passes {p**4} {p**2} 0 0 {f} {f*p} (sweep {p**4} 1 {f} 0 (0,1)) = true
    rw [seed]
    exact {child2.name}.2.resolve_left (by decide)

end {namespace}
#print axioms {namespace}.no_cube_{p}
""")
    main = "\n".join("import "+mod for mod in modules)
    main += f"\n\nnamespace {namespace}\nopen A089026TwoDigit\n\n"
    main += "\n".join(main_proofs)
    (out / f"{namespace}.lean").write_text(main)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", choices=(16843, 2124679), type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    generate(args.prime, args.output)
