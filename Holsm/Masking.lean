module

public import Holsm.Roll
public import Holsm.Exhaustion

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {x y : p.G} {z t w : Site} {R : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (r : Representation σ F)

open Ward

namespace Representation

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

def evalAt (f : I ↪ Site) : Op (Spins σ I) →ₗ[ℂ] ℂ where
  toFun X := ⟪r.v,r.π f X r.v⟫_ℂ
  map_add' X Y := by rw [map_add,add_apply,inner_add_right]
  map_smul' c X := by rw [map_smul,smul_apply,inner_smul_right]; rfl

end Representation

lemma Model.test_zero (A : Model σ ι) (R s : ℝ) (v : Plane) : A.test R ∅ s v = 0 := by
  simp [Model.test,meter,Model.patchContact,Model.patchCurrent,contactAt,flow,field,
    diamag,bracket,mult]

namespace Clear

variable (c : Clear A p J R)

include c in
lemma mask_radius {x : p.G} (hm : (mask A R p x (core p J)).Nonempty) :
    ‖xy (p.line x)‖ ≤ side p.G/J/100+(R+J) := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hz
  have hh : sep p.d 0 (x+p.q z) ≤ side p.G/J/100 := patch_iff.mp hv
  have ht : sep p.d (x+p.q z) x ≤ R+J := by
    rw [sep,add_sub_cancel_left]
    exact (p.shortest.short _).trans (Model.short_window c.reg.size c.radius ⟨z,hu⟩)
  have he := c.reg.room.grid.tri 0 (x+p.q z) x
  rw [c.reg.room.grid.sep_symm 0 x,sep,sub_zero] at he
  exact he.trans (add_le_add hh ht)

lemma unwrapped {x : p.G} (hm : (mask A R p x (core p J)).Nonempty) :
    (c.unrolled.roll x).trans (cell p 0) = move (p.line x) (inc (A.window R)) := by
  apply Function.Embedding.ext
  intro i
  have h : 3*‖xy (p.line x+i.val)‖ < side p.G/J := by
    rw [xy_add]
    linarith [norm_add_le (xy (p.line x)) (xy i),c.mask_radius hm,c.wide,
      Model.short_window c.reg.size c.radius i,c.reg.size.pos,c.radius]
  have hh := p.nearest.unique c.reg.space h
  rw [map_add,p.shortest.section'] at hh
  change 0+p.cut (x+p.q i) = p.line x+i.val
  rw [zero_add,hh]

lemma evaluation (hl : J ≤ M) (x : p.G) (s : ℝ) (v : Plane) :
    (r.evalAt (cell p 0) (anchored p.d c.reg.room.term c.reg.room.herm
      (polarization p.d (atom A p) (core p J) M A.ρ v) R s x)).re =
      r.read A R (mask A R p x (core p J)) s v := by
  rw [← c.unrolled.roll_test hl]
  by_cases hm : (mask A R p x (core p J)).Nonempty
  · change (⟪r.v,r.π (cell p 0) _ r.v⟫_ℂ).re = _
    rw [r.nest,c.unwrapped hm,r.same]
    rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hm,Model.test_zero,map_zero,map_zero,
      Complex.zero_re,r.read_zero]

include c in
lemma average (hl : J ≤ M) (s : ℝ) (v : Plane) :
    kubo p.d c.reg.room.term c.reg.room.herm (atom A p) (core p J) M A.ρ
      (fun X => ⟪r.v,r.π (cell p 0) X r.v⟫_ℂ) R s v =
        (∑ x, r.read A R (mask A R p x (core p J)) s v)/vol p.G := by
  refine (kubo_mean c.reg.room.grid c.reg.room.term c.reg.room.herm _ _ _ _
    (r.evalAt (cell p 0)) _ _ _).trans ?_
  exact congrArg (· / vol p.G) (Finset.sum_congr rfl fun i _ => c.evaluation r hl i s v)

end Clear

end Spin

end Holsm
