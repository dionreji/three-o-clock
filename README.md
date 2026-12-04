# Lean formalization: three-clock timed automata with additive constraints

This repository is the Lean 4 formalisation of the undecidability of emptiness problem for three-clock timed automata with additive constraints. It reduces the binary Post correspondence problem (PCP)
to emptiness of timed automata with three clocks, zero resets, and additive clock
constraints.

## What is proved

All results are in the namespace `ThreeClock`.

| Theorem | Statement |
|---|---|
| `pcp_iff_accepts` | `build I` accepts some finite timed word iff the PCP instance `I` has a solution. |
| `build_restricted` | `build I` uses one letter and only the guards `x = 1`, `y = 1`, `z = 1`, `z + x = 1`, `z + y = 1`. |
| `primrec_build` | The reduction `build` is primitive recursive. |
| `pcp_manyOneReducible` | Binary PCP many-one reduces to nonemptiness (`PCP ≤₀ fun A => ¬ A.LangEmpty`). |
| `langEmpty_undecidable` | Assuming `¬ ComputablePred PCP`, emptiness is not computable. |
| `restricted_langEmpty_undecidable` | Under the same assumption, no computable function decides emptiness, even on the restricted class. |

Three clocks and zero-only updates are built into the automaton type `TA`. Guards range
over the paper's atoms `c # n`, `c - d # n`, and `c + d # n`, where
`# ∈ {<, =, >}` and `n ∈ ℕ`. A timed word is accepted if it labels a run that ends in a
final location. Timestamps are absolute and nondecreasing.

**Assumption.** Mathlib does not contain the undecidability of PCP (Post, 1946).
The two undecidability theorems therefore take Post's theorem for binary PCP as the
explicit hypothesis `¬ ComputablePred PCP`. Everything else is proved, including the
correctness and primitive recursiveness of the reduction. `AxiomCheck.lean` shows that
the main theorems use only Lean's standard axioms: `propext`, `Classical.choice`, and
`Quot.sound`.

## Files

| File | Contents |
|---|---|
| `ThreeClock/Automata.lean` | Syntax and semantics of the timed automata, timed words, and reachability. |
| `ThreeClock/PCP.lean` | Binary PCP. |
| `ThreeClock/Encoding.lean` | The word encoding `E`, with values in `(0, 1)`, and its injectivity. |
| `ThreeClock/Construction.lean` | The automaton `build I`, the edge membership lemmas, and `build_restricted`. |
| `ThreeClock/Soundness.lean` | The invariant on `c - z` and the proof that accepting runs give PCP solutions. |
| `ThreeClock/Completeness.lean` | Construction of accepting runs from PCP solutions, including the frame-interleaving lemma. |
| `ThreeClock/Reduction.lean` | The correctness of the reduction. |
| `ThreeClock/Computability.lean` | Encodings, primitive recursiveness of `build`, and the undecidability theorems. |

## Building

The project is pinned to Lean `v4.36.0` and Mathlib `v4.36.0`.

```
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```


