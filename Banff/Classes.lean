module

public import Banff.Basic

@[expose] public section

/-!
# Inclusions between the Banff classes that do not need the main lemma

* `IsBanff'` ⊆ `IsBanff`: an arrow from a source or to a sink is a covering
  pair, and a quiver without arrows is acyclic.
* `IsClassP'` ⊆ `IsClassP`: deleting a source/sink is a triangular extension
  by a singleton.
* `IsBanff'` ⊆ `IsClassP'` for nonempty quivers (Bucher–Machacek
  Proposition 3.4, as used by Ervin–Jackson): the source/sink step of `B'`
  is already a `P'` step, and a nonempty quiver without arrows is built from
  singletons.
-/

namespace Banff

attribute [local instance] Classical.propDecidable

open ClusterQuiver

variable {V : Type} [Fintype V] {Q : ClusterQuiver V}

/-- An arrow out of a source is a covering pair: a bi-infinite path through it
would need an arrow into the source. -/
theorem coveringPair_of_source {i j : V} (harr : Q.Arrow i j) (hi : Q.Source i) :
    Q.CoveringPair i j := by
  refine ⟨harr, ?_⟩
  rintro ⟨p, hp, hp0, -⟩
  have h := hp (-1)
  simp only [show (-1 : ℤ) + 1 = 0 from rfl, hp0] at h
  exact hi (p (-1)) h

/-- An arrow into a sink is a covering pair. -/
theorem coveringPair_of_sink {i j : V} (harr : Q.Arrow i j) (hj : Q.Sink j) :
    Q.CoveringPair i j := by
  refine ⟨harr, ?_⟩
  rintro ⟨p, hp, -, hp1⟩
  have h := hp 1
  rw [hp1] at h
  exact hj (p 2) h

/-- `B' ⊆ B`. -/
theorem banff'_subset_banff {W : Type} {R : ClusterQuiver W}
    (h : IsBanff' W R) : IsBanff W R :=
  IsBanff'.rec (motive := fun W R _ => IsBanff W R)
    (fun hno => IsBanff.acyclic (ClusterQuiver.acyclic_of_forall_not_arrow _ hno))
    (fun _ hmut ih => IsBanff.mutEquiv ih hmut)
    (fun harr hss _ _ ih₁ ih₂ =>
      match hss with
      | Or.inl hi => IsBanff.covering (coveringPair_of_source harr hi) ih₁ ih₂
      | Or.inr hj => IsBanff.covering (coveringPair_of_sink harr hj) ih₁ ih₂)
    h

/-- `P' ⊆ P`. -/
theorem classP'_subset_classP {W : Type} {R : ClusterQuiver W}
    (h : IsClassP' W R) : IsClassP W R :=
  IsClassP'.rec (motive := fun W R _ => IsClassP W R)
    IsClassP.trivial
    (fun _ hmut ih => IsClassP.mutEquiv ih hmut)
    (fun {W} _ {R} {i} hi _ ih => by
      haveI : Unique ↥({i} : Set W) :=
        ⟨⟨i, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
      refine IsClassP.triangular (s := ({i} : Set W)) ?_ IsClassP.trivial ih
      rcases hi with hi | hi
      · left
        intro a ha j _
        have hai : a = i := ha
        subst hai
        exact hi j
      · right
        intro a ha j _
        have hai : a = i := ha
        subst hai
        exact hi j)
    h

/-- A nonempty quiver without arrows is in `P'`: peel off one vertex at a
time; every vertex is a source. -/
theorem classP'_of_noArrows [Nonempty V] (hno : ∀ i j, ¬ Q.Arrow i j) :
    IsClassP' V Q := by
  -- Strong induction on the number of vertices.
  suffices h : ∀ n : ℕ, ∀ (W : Type) [Fintype W] [Nonempty W],
      Nat.card W = n → ∀ Q : ClusterQuiver W, (∀ i j, ¬ Q.Arrow i j) →
      IsClassP' W Q by
    exact h (Nat.card V) V rfl Q hno
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro W _ _ hcard Q hno
      by_cases h1 : Nat.card W = 1
      · haveI : Unique W := by
          obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.mp h1
          exact ⟨⟨Classical.arbitrary W⟩, fun b => hsub.elim b _⟩
        exact IsClassP'.trivial
      · obtain ⟨i⟩ : Nonempty W := inferInstance
        have hlt : Nat.card ↥(({i} : Set W)ᶜ) < n := by
          have hsum := Set.ncard_add_ncard_compl ({i} : Set W)
          rw [Set.ncard_singleton] at hsum
          have e1 : Nat.card ↥(({i} : Set W)ᶜ) = ({i} : Set W)ᶜ.ncard :=
            Nat.card_coe_set_eq _
          have hn : 0 < n := hcard ▸ Nat.card_pos
          omega
        have hex : ∃ j : W, j ≠ i := by
          by_cases hex : ∃ j : W, j ≠ i
          · exact hex
          · exfalso
            apply h1
            rw [Nat.card_eq_one_iff_unique]
            refine ⟨⟨fun a b => ?_⟩, ⟨i⟩⟩
            have ha : a = i := by
              by_contra ha
              exact hex ⟨a, ha⟩
            have hb : b = i := by
              by_contra hb
              exact hex ⟨b, hb⟩
            rw [ha, hb]
        obtain ⟨j, hj⟩ := hex
        haveI : Nonempty ↥(({i} : Set W)ᶜ) :=
          ⟨⟨j, by simp [hj]⟩⟩
        exact IsClassP'.sourceSink (Or.inl (fun a => hno a i))
          (ih _ hlt _ rfl _ (fun a b => hno a b))

/-- `B' ⊆ P'` for nonempty quivers. -/
theorem banff'_subset_classP' {W : Type} [Fintype W] [Nonempty W]
    {R : ClusterQuiver W} (h : IsBanff' W R) : IsClassP' W R :=
  IsBanff'.rec (motive := fun W R _ => Nonempty W → IsClassP' W R)
    (fun hno hne => by
      haveI := hne
      exact classP'_of_noArrows hno)
    (fun _ hmut ih hne => IsClassP'.mutEquiv (ih hne) hmut)
    (fun {W} _ {R} {i j} harr hss _ _ ih₁ ih₂ _ => by
      have hij : i ≠ j := fun he => by
        subst he
        exact R.arrow_irrefl i harr
      rcases hss with hi | hj
      · exact IsClassP'.sourceSink (Or.inl hi)
          (ih₁ ⟨⟨j, by simp [Ne.symm hij]⟩⟩)
      · exact IsClassP'.sourceSink (Or.inr hj)
          (ih₂ ⟨⟨i, by simp [hij]⟩⟩))
    h inferInstance

end Banff
