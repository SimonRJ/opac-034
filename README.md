# OPAC-034 · Do sources and sinks suffice for Banff?

Lean 4 formalisation of Ervin and Jackson’s theorem that source and sink cuts suffice for Banff quivers. This repository holds the shared Banff development; the companion repository [SimonRJ/opac-035](https://github.com/SimonRJ/opac-035) depends on it and re-exports the OPAC-035 corollary, so the proof code lives in exactly one place.

Formalisation of Ervin–Jackson, *Answering two OPAC problems involving Banff
quivers*, Algebraic Combinatorics 7 (2024), 853–860
([arXiv:2305.17194](https://arxiv.org/abs/2305.17194),
[doi:10.5802/alco.352](https://doi.org/10.5802/alco.352)), answering
Bucher–Machacek's OPAC-034 and OPAC-035
([OPAC blog post](https://realopacblog.wordpress.com/2021/01/10/banff-louise-and-class-p-quivers/)).

**Status: fully Lean-verified (2026-12-18).** `lake build` succeeds from a
clean project build directory; there is no `sorry`/`admit`/`native_decide`
or custom axiom anywhere in the development; and `#print axioms` (see
`AxiomCheck.lean`) shows both main theorems depend only on the standard
axioms `propext`, `Classical.choice`, `Quot.sound`:

```
'Banff.banff_eq_banff'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Banff.banff_subset_classP' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Toolchain: Lean 4.37.0, Mathlib v4.37.0 (latest stable, 2026-12-15).
Total development: ~1,300 lines
across `Banff/{Basic,Classes,Acyclic,Covering,Flip,Sequence,Main}.lean`.

Version history: first fully verified 2026-12-18 on Lean 4.19.0 /
Mathlib v4.19.0, then ported the same day to Lean 4.37.0 / Mathlib v4.37.0
and re-verified from a clean build (same axiom check output as above).
The port changed no statements or definitions: only the new Lean module
system headers (`module`, `public import`, `@[expose] public section`),
renamed order classes (`IsTrichotomous`/`IsIrrefl`/`IsAntisymm`/`IsTotal`
→ `Std.Trichotomous`/`Std.Irrefl`/`Std.Antisymm`/`Std.Total`),
`Set.Nat.card_coe_set_eq` → `Nat.card_coe_set_eq`,
`Finset.nonempty_iff_ne_empty` → `Finset.ne_empty_iff_nonempty`, and
deprecated names (`if_pos`/`if_neg`/`if_false`/`push_neg` →
`ite_eq_left`/`ite_eq_right`/`ite_false`/`push Not`).

## Statements

- **OPAC-034** (Ervin–Jackson Theorem 3.3): `B = B'`, i.e. every Banff quiver
  can be verified to be Banff using only covering pairs involving a source or
  a sink. In Lean: `Banff.banff_subset_banff'` and
  `Banff.banff'_subset_banff`.
- **OPAC-035** (Ervin–Jackson Corollary 3.4): every (nonempty) Banff quiver
  is in class `P`. In Lean: `Banff.banff_subset_classP`. Nonemptiness is
  explicit: the empty quiver is Banff (acyclic) but `P` is built from the
  one-vertex quiver by mutation and triangular extension, so the empty quiver
  is not in `P`. The literature implicitly takes quivers to have `n ≥ 1`
  vertices.

## Statement fidelity

- A quiver on a finite vertex type `V` is encoded by its skew-symmetric
  exchange matrix `b : V → V → ℤ` (`Banff.ClusterQuiver`), where `b i j > 0`
  means `b i j` arrows `i → j`. This is the standard bijection between finite
  quivers without loops or 2-cycles (Ervin–Jackson Definition 2.1, vertices
  labelled `1, …, n`) and skew-symmetric integer matrices; here the vertex set
  is an arbitrary finite type rather than `Fin n`, which only makes the
  statements more general.
- Mutation is the Fomin–Zelevinsky matrix mutation formula, equivalent to the
  three-step quiver mutation of Definition 2.2.
- `Banff.IsBanff`, `IsBanff'`, `IsClassP`, `IsClassP'` are the inductive
  classes of Definitions 2.13, 2.14, 2.17, 2.18 ("smallest class such that…"
  = inductive predicate). Two clauses are written intrinsically:
  - Triangular extension (Definition 2.8) of the two induced subquivers on a
    subset `s` and its complement, with all cross arrows pointing one way.
    Every triangular extension of two quivers is, up to relabelling vertices,
    of this form, and conversely.
  - `P'` triangular extension with the trivial quiver: the new vertex is a
    source or a sink, so the clause is "delete a source or sink stays in
    `P'`". Conversely deleting a source/sink exhibits the quiver as a
    triangular extension of the deletion with a singleton.
- Covering pair (Definition 2.9) is defined exactly as in the paper: an arrow
  `i → j` not part of any bi-infinite path `p : ℤ → V` (reindexed so
  `p 0 = i`, `p 1 = j`).
- Acyclic means no directed cycle (`TransGen Arrow i i` for no `i`).

## Proof outline (following Ervin–Jackson §3)

1. `B' ⊆ B`: source/sink arrows are covering pairs; arrowless quivers are
   acyclic. (`Banff/Classes.lean`)
2. `B' ⊆ P'` (nonempty) and `P' ⊆ P`: the `B'` step deletes a source/sink,
   which is a `P'` step; arrowless nonempty quivers are built from singletons.
   (`Banff/Classes.lean`)
3. Acyclic quivers are in `B'`: topological ordering gives a source with an
   outgoing arrow; induct on vertices. (`Banff/Acyclic.lean`)
4. Covering pair dichotomy (Proposition 2.10, needed direction): if a cycle
   reaches `i` and a cycle is reachable from `j`, then `i → j` lies on a
   bi-infinite path. (`Banff/Covering.lean`)
5. Lemma 3.2: from a covering pair `(i, j)`, a sequence of source (resp.
   sink) mutations avoiding `i, j` makes `i` a source (resp. `j` a sink),
   preserving the arrow `i → j`. Mutating at a source/sink only flips incident
   arrows, so the whole sequence is a sign flip on the upstream (resp.
   downstream) vertex set.
6. Main induction on the Banff derivation gives `B ⊆ B'`; OPAC-035 follows
   from (2).

## Progress

- [x] Definitions, mutation, source/sink flip lemmas (`Banff/Basic.lean`)
- [x] `B' ⊆ B`, `P' ⊆ P`, `B' ⊆ P'` (`Banff/Classes.lean`)
- [x] Acyclic ⇒ `B'` (`Banff/Acyclic.lean`)
- [x] Covering-pair cycle dichotomy (`Banff/Covering.lean`)
- [x] Sign-flip mutation sequences + deletion commutation (`Banff/Flip.lean`)
- [x] Lemma 3.2 (source/sink mutation sequence) (`Banff/Sequence.lean`)
- [x] Main theorems OPAC-034 (`Banff.banff_eq_banff'`), OPAC-035
      (`Banff.banff_subset_classP`); axiom check (`AxiomCheck.lean`)

## Building

Lean 4.37.0, Mathlib v4.37.0 (pinned in `lean-toolchain` / `lakefile.toml`).

```
lake exe cache get Mathlib.Tactic Mathlib.Order.Extension.Linear
lake build
lake env lean AxiomCheck.lean   # axiom check for the two main theorems
```

## Attribution

Formalisation written by Muse (Meta) for Simon Watts's problem
programme, December 2026, formalising Ervin–Jackson's published proof;
please cite their paper for the mathematics. Independent review is welcome,
particularly of the formal statement. The Lean code is available under the
[MIT licence](LICENSE).
