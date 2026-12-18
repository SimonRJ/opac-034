module

public import Banff.Acyclic

@[expose] public section

/-!
# Covering pairs and cycles upstream/downstream

Ervin–Jackson Proposition 2.10 (Muller): an arrow `i → j` lies on a
bi-infinite path iff there is a directed cycle on a path ending at `i` and a
directed cycle on a path beginning at `j`.  We only need the direction:
if both kinds of cycle exist, then `(i, j)` is not a covering pair.  Hence
for a covering pair, either no cycle reaches `i` or no cycle is reachable
from `j`.
-/

namespace Banff

attribute [local instance] Classical.propDecidable

open ClusterQuiver

variable {V : Type} {Q : ClusterQuiver V}

/-- Vertices that can reach `i` and are reachable from a directed cycle.
Every such vertex has a predecessor of the same kind, which allows building
an infinite backward path ending at `i`. -/
def UpstreamCycle (Q : ClusterQuiver V) (i a : V) : Prop :=
  Q.Reach a i ∧ ∃ c, Relation.TransGen Q.Arrow c c ∧ Q.Reach c a

/-- Vertices reachable from `j` that can reach a directed cycle. -/
def DownstreamCycle (Q : ClusterQuiver V) (j b : V) : Prop :=
  Q.Reach j b ∧ ∃ c, Relation.TransGen Q.Arrow c c ∧ Q.Reach b c

/-- A directed cycle/path of positive length has a first step. -/
theorem transGen_exists_head {a b : V}
    (h : Relation.TransGen Q.Arrow a b) :
    ∃ c, Q.Arrow a c ∧ Q.Reach c b := by
  induction h with
  | single h => exact ⟨_, h, Q.reach_refl _⟩
  | tail _ h ih =>
      obtain ⟨c, hac, hcb⟩ := ih
      exact ⟨c, hac, Q.reach_trans hcb (Q.reach_of_arrow h)⟩

theorem exists_predecessor_upstreamCycle {i a : V}
    (ha : UpstreamCycle Q i a) :
    ∃ b, UpstreamCycle Q i b ∧ Q.Arrow b a := by
  obtain ⟨hai, c, hcyc, hca⟩ := ha
  rcases Relation.ReflTransGen.cases_tail hca with rfl | ⟨d, hcd, hda⟩
  · -- `a = c` lies on a cycle; take the predecessor on the cycle.
    obtain ⟨d, hcd, hda⟩ := Relation.TransGen.tail'_iff.mp hcyc
    exact ⟨d, ⟨Q.reach_trans (Q.reach_of_arrow hda) hai, a, hcyc, hcd⟩, hda⟩
  · exact ⟨d, ⟨Q.reach_trans (Q.reach_of_arrow hda) hai, c, hcyc, hcd⟩, hda⟩

theorem exists_successor_downstreamCycle {j b : V}
    (hb : DownstreamCycle Q j b) :
    ∃ a, DownstreamCycle Q j a ∧ Q.Arrow b a := by
  obtain ⟨hjb, c, hcyc, hbc⟩ := hb
  rcases Relation.ReflTransGen.cases_head hbc with rfl | ⟨d, hbd, hdc⟩
  · -- `b = c` lies on a cycle; take the successor on the cycle.
    obtain ⟨d, hbd, hdb⟩ := transGen_exists_head hcyc
    exact ⟨d, ⟨Q.reach_trans hjb (Q.reach_of_arrow hbd), b, hcyc, hdb⟩, hbd⟩
  · exact ⟨d, ⟨Q.reach_trans hjb (Q.reach_of_arrow hbd), c, hcyc, hdc⟩, hbd⟩

/-- If there is a cycle upstream of `i` and a cycle downstream of `j`, then
the arrow `i → j` lies on a bi-infinite path, so `(i, j)` is not a covering
pair. -/
theorem not_coveringPair_of_cycles {i j : V} (harr : Q.Arrow i j)
    (hup : ∃ c, Relation.TransGen Q.Arrow c c ∧ Q.Reach c i)
    (hdown : ∃ c, Relation.TransGen Q.Arrow c c ∧ Q.Reach j c) :
    ¬ Q.CoveringPair i j := by
  intro hcov
  apply hcov.2
  -- Infinite backward path ending at `i`, by iterating a choice of predecessor.
  have hi : UpstreamCycle Q i i := ⟨Q.reach_refl i, hup⟩
  choose f hf using fun a : {a // UpstreamCycle Q i a} =>
    exists_predecessor_upstreamCycle a.2
  -- `f a : V`, `hf a : UpstreamCycle Q i (f a) ∧ Q.Arrow (f a) a`
  let F : {a // UpstreamCycle Q i a} → {a // UpstreamCycle Q i a} :=
    fun a => ⟨f a, (hf a).1⟩
  let p : ℕ → V := fun n => (F^[n] ⟨i, hi⟩ : V)
  have hp0 : p 0 = i := rfl
  have hpstep : ∀ n, Q.Arrow (p (n + 1)) (p n) := by
    intro n
    have h := (hf (F^[n] ⟨i, hi⟩)).2
    simpa [p, F, Function.iterate_succ_apply'] using h
  -- Infinite forward path starting at `j`.
  have hj : DownstreamCycle Q j j := ⟨Q.reach_refl j, hdown⟩
  choose g hg using fun b : {b // DownstreamCycle Q j b} =>
    exists_successor_downstreamCycle b.2
  let G : {b // DownstreamCycle Q j b} → {b // DownstreamCycle Q j b} :=
    fun b => ⟨g b, (hg b).1⟩
  let q : ℕ → V := fun n => (G^[n] ⟨j, hj⟩ : V)
  have hq0 : q 0 = j := rfl
  have hqstep : ∀ n, Q.Arrow (q n) (q (n + 1)) := by
    intro n
    have h := (hg (G^[n] ⟨j, hj⟩)).2
    simpa [q, G, Function.iterate_succ_apply'] using h
  -- Glue the two paths at the arrow `i → j`.
  refine ⟨fun n => if n ≤ 0 then p (-n).toNat else q (n - 1).toNat, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : n ≤ 0
    · by_cases hn' : n = 0
      · subst hn'
        simp [hp0, hq0, harr]
      · have h1 : n + 1 ≤ 0 := by omega
        have h2 : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
        simp only [ite_eq_left hn, ite_eq_left h1]
        rw [h2]
        exact hpstep _
    · have h1 : ¬ (n + 1 ≤ 0) := by omega
      have h2 : (n + 1 - 1).toNat = (n - 1).toNat + 1 := by omega
      simp only [ite_eq_right hn, ite_eq_right h1]
      rw [h2]
      exact hqstep _
  · simp [hp0]
  · simp [hq0]

/-- For a covering pair `(i, j)`, either no directed cycle reaches `i`, or no
directed cycle is reachable from `j` (Ervin–Jackson Proposition 2.10, the
direction we need). -/
theorem coveringPair_cycle_dichotomy {i j : V} (hcov : Q.CoveringPair i j) :
    (∀ c, Q.Reach c i → ¬ Relation.TransGen Q.Arrow c c) ∨
    (∀ c, Q.Reach j c → ¬ Relation.TransGen Q.Arrow c c) := by
  by_cases hup : ∃ c, Relation.TransGen Q.Arrow c c ∧ Q.Reach c i
  · right
    intro c hjc hcyc
    exact not_coveringPair_of_cycles hcov.1 hup ⟨c, hcyc, hjc⟩ hcov
  · left
    intro c hci hcyc
    exact hup ⟨c, hcyc, hci⟩

end Banff
