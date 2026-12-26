module

public import Holsm.Weave

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {ρ : ι → Plane} {w : ι → κ → ℝ} {J r : ℝ}
variable {s : Source} {z : κ → s.G} {B : ι → s.G → Op s.E}

open Classical in
def mask (s : Source) (B : ι → s.G → Op s.E) (a : ι) (i : s.G) :=
  if i ∈ s.inside then B a i else 0

/-- Intracell data of an observation. The stencil is only used in
the proof. The response itself uses the actual positions ρ. -/
structure Decorated (s : Source) (ρ : ι → Plane) (z : κ → s.G) (w : ι → κ → ℝ)
    (B : ι → s.G → Op s.E) (J : ℝ) : Prop where
  stencil : Stencil s.d ρ z w J
  interp : s.n = weave z w B
  localProbe : ∀ a, LocalProbe s J (mask s B a)

def fringe (s : Source) (z : κ → s.G) (w : ι → κ → ℝ) (B : ι → s.G → Op s.E) :=
  s.probe - weave z w (mask s B)

namespace Decorated

lemma supported (m : Realized s J) (a : Decorated s ρ z w B J)
    (i : s.G) (hi : i ∉ s.edge J) : fringe s z w B i = 0 := by
  classical
  have hj := m.micro.grid.jpos
  have ht : sep s.d i i ≤ J := by rw [m.micro.grid.sep_self]; exact hj.le
  have hp (k) : sep s.d i (i-z k) ≤ J := by
    rw [sep,sub_sub_cancel]
    exact a.stencil.short k
  rw [fringe,Pi.sub_apply]
  by_cases hl : i ∈ s.core J
  · have hh := Source.core_iff.mp hl
    simp only [Source.probe,hh i ht,ite_true,a.interp,weave,mask,hh _ (hp _),sub_self]
  · have h (y) (hy : sep s.d i y ≤ J) : y ∉ s.inside :=
      fun he => hi (Source.edge_iff.mpr ⟨⟨_,he,hy⟩,hl⟩)
    simp [Source.probe,h i ht,weave,mask,h _ (hp _)]

lemma fringe_bound (m : Realized s J) (a : Decorated s ρ z w B J) (i : s.G) :
    ‖fringe s z w B i‖ ≤ J+J^4 := by
  rw [fringe,Pi.sub_apply]
  exact (norm_sub_le ..).trans (add_le_add (s.probe_bound m _) (a.stencil.weave_bound
    (fun j => (a.localProbe j).bound) _))

def fringeCost (J : ℝ) := 2*(J+J^4)^2

lemma fringe_sum (m : Realized s J) (a : Decorated s ρ z w B J)
    (hr : r ∈ Ioc (0:ℝ) 1) (S : Finset (AddChar s.G ℂ)) :
    ∑ p ∈ S, response m.pos.1 r (four p (fringe s z w B)) s.Ω ≤
      (s.edge J).card*fringeCost J := by
  let A := fringe s z w B
  let F := fun i => ‖A i s.Ω‖^2 + ‖star (A i) s.Ω‖^2
  have hh (i) (_ : i ∈ s.edge J) : F i ≤ fringeCost J := by
    have hh' (Y : Op s.E) (hy : ‖Y‖ ≤ J+J^4) : ‖Y s.Ω‖^2 ≤ (J+J^4)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((Y.le_opNorm s.Ω).trans (by rw [m.unit,mul_one]; exact hy)) 2
    exact (add_le_add (hh' (A i) (a.fringe_bound m i))
      (hh' _ ((norm_star (A i)).le.trans (a.fringe_bound m i)))).trans_eq (by unfold fringeCost; ring)
  have hz (i) (_ : i ∈ (Finset.univ : Finset s.G)) (hi : i ∉ s.edge J) : F i = 0 := by
    simp only [F,A,a.supported m i hi,star_zero]
    simp
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ => response_nn m.pos r _ _)).trans
    ((Finset.sum_le_sum fun p _ => response_mass m.pos hr _ _).trans ?_)
  rw [Finset.sum_add_distrib,star_parseval]
  simp only [four_act,four_parseval]
  rw [← Finset.sum_add_distrib,← Finset.sum_subset (Finset.subset_univ _) hz]
  exact (Finset.sum_le_card_nsmul _ _ _ hh).trans_eq (by rw [nsmul_eq_mul])

end Decorated

end Holsm
