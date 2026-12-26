module

public import Holsm.Placement

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

/-- A vector representation of the local matrix algebras in a single
translation-invariant state. Cyclicity is unnecessary. -/
structure Representation (σ F : Type) [Fintype σ] [DecidableEq σ]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] where
  π : ∀ {I : Type} [Fintype I] [DecidableEq I], (I ↪ Site) → Op (Spins σ I) →⋆ₐ[ℂ] Op F
  v : F
  unit : ‖v‖ = 1
  nest : ∀ {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (e : I ↪ K) (f : K ↪ Site) X, π f (onSites σ e X) = π (e.trans f) X
  same : ∀ {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ Site) X t,
    ⟪v,π (move t f) X v⟫_ℂ = ⟪v,π f X v⟫_ℂ

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {r : Representation σ F} {X X' Y Y' : Op F} {t : Site}

namespace Representation

def atSite (r : Representation σ F) (A : Model σ ι) (t : Site) :=
  r.π (move t (inc A.S)) A.h

def localH (r : Representation σ F) (A : Model σ ι) (f : I ↪ Site) :=
  ∑ t ∈ touch f (inc A.S), r.atSite A t

/-- Minimum of the energy per site among *all* invariant states on the
finite local matrix algebras, compared only on the one interaction. -/
def minimum (r : Representation σ F) (A : Model σ ι) :=
  ∀ ω : Invariant σ, (⟪r.v,r.π (inc A.S) A.h r.v⟫_ℂ).re ≤ (ω.value (inc A.S) A.h).re

lemma comm (r : Representation σ F) (f : I ↪ Site) (g : K ↪ Site)
    (h : ∀ i j, f i ≠ g j) (B : Op (Spins σ I)) (D : Op (Spins σ K)) :
    Commute (r.π f B) (r.π g D) := by
  let s := sites f ∪ sites g
  let e := withinSites f (show sites f ⊆ s from Finset.subset_union_left)
  let d := withinSites g (show sites g ⊆ s from Finset.subset_union_right)
  have ht := (onSites_commute e d (fun i j he => h i j (congrArg Subtype.val he)) B D).map (r.π (inc s))
  rw [r.nest,r.nest] at ht
  exact ht

lemma herm (r : Representation σ F) (A : Model σ ι) (z : Site) : star (r.atSite A z) = r.atSite A z := by
  rw [atSite,← map_star,A.herm]

omit [DecidableEq I] in
lemma local_herm (r : Representation σ F) (A : Model σ ι) (f : I ↪ Site) :
    IsSelfAdjoint (r.localH A f) := by
  change star _ = _
  simp only [localH,star_sum,r.herm]

lemma outside (r : Representation σ F) (A : Model σ ι) (f : I ↪ Site) {z : Site}
    (h : z ∉ touch f (inc A.S)) (B : Op (Spins σ I)) :
    Commute (r.atSite A z) (r.π f B) :=
  r.comm _ _ (fun i j he => h (touches.mpr ⟨j,i,he.symm⟩)) _ _

lemma bound (r : Representation σ F) (h : Bounds A J) (t : Site) : ‖r.atSite A t‖ ≤ J :=
  (NonUnitalStarAlgHom.norm_apply_le (r.π _) _).trans h.energy

/-- Translation on local operators using a shared finite support. -/
def Along (r : Representation σ F) (t : Site) (X Y : Op F) : Prop :=
  ∃ s : Finset Site, ∃ B, X = r.π (inc s) B ∧ Y = r.π (move t (inc s)) B

namespace Along

lemma localOp (r : Representation σ F) (f : I ↪ Site) (B : Op (Spins σ I)) (t : Site) :
    r.Along t (r.π f B) (r.π (move t f) B) :=
  ⟨sites f,onSites σ (withinSites f (le_refl _)) B,by rw [r.nest]; rfl,by rw [r.nest]; rfl⟩

lemma expect (h : r.Along t X X') : ⟪r.v,X' r.v⟫_ℂ = ⟪r.v,X r.v⟫_ℂ := by
  obtain ⟨s,B,rfl,rfl⟩ := h
  exact r.same _ _ _

lemma extend (h : r.Along t X X') :
    ∃ u : Finset Site, ∀ s : Finset Site, u ⊆ s →
      ∃ B, X = r.π (inc s) B ∧ X' = r.π (move t (inc s)) B := by
  obtain ⟨u,B,rfl,rfl⟩ := h
  refine ⟨u,fun s hs => ?_⟩
  let e := withinSites (inc u) (show sites (inc u) ⊆ s by rwa [sites_inc])
  exact ⟨onSites σ e B,(r.nest e (inc s) B).symm,(r.nest e (move t (inc s)) B).symm⟩

lemma pair (h : r.Along t X X') (k : r.Along t Y Y') :
    ∃ s : Finset Site, ∃ B D,
      X = r.π (inc s) B ∧ X' = r.π (move t (inc s)) B ∧
      Y = r.π (inc s) D ∧ Y' = r.π (move t (inc s)) D := by
  obtain ⟨u,hu⟩ := h.extend
  obtain ⟨v,hv⟩ := k.extend
  obtain ⟨B,hB⟩ := hu (u∪v) Finset.subset_union_left
  obtain ⟨D,hD⟩ := hv (u∪v) Finset.subset_union_right
  exact ⟨_,B,D,hB.1,hB.2,hD⟩

lemma add (h : r.Along t X X') (k : r.Along t Y Y') : r.Along t (X+Y) (X'+Y') := by
  obtain ⟨s,B,D,rfl,rfl,rfl,rfl⟩ := h.pair k
  exact ⟨_,B+D,(map_add ..).symm,(map_add ..).symm⟩

lemma mul (h : r.Along t X X') (k : r.Along t Y Y') : r.Along t (X*Y) (X'*Y') := by
  obtain ⟨s,B,D,rfl,rfl,rfl,rfl⟩ := h.pair k
  exact ⟨_,B*D,(map_mul ..).symm,(map_mul ..).symm⟩

lemma adj (h : r.Along t X X') : r.Along t (star X) (star X') := by
  obtain ⟨s,B,rfl,rfl⟩ := h
  exact ⟨_,star B,(map_star ..).symm,(map_star ..).symm⟩

end Along

end Representation

end Spin

end Holsm
