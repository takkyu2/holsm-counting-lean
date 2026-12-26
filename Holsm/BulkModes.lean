module

public import Holsm.Bundle

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

open RayBound

lemma moment_weight {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    r * ((r+x)*x^2) ≤ 2 * (r^4+x^4) := by
  rcases le_total x r with h|h
  · calc
      _ ≤ r*((r+r)*r^2) := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ x^4 by positivity]
  calc
    _ ≤ x*((x+x)*x^2) := by gcongr
    _ ≤ _ := by linarith [show 0 ≤ r^4 by positivity]

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}
variable {J K γ c ρ : ℝ}

def Bottom (N : BulkNet) := ∀ i, (N.src i).K (N.omega i) = 0

def opticalCost (J : ℝ) := 2*width J+1

lemma Scales.full (h : N.Scales J K γ c ρ) (hb : N.Bottom)
    (hr : r ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ i in atTop, ∀ p x, matchesAt (N.src i).d p x → ‖x-0‖ ≤ Real.pi →
      r*N.readings r i p ≤ opticalCost J*(r^4+‖x‖^4) := by
  apply N.uniform_mesh
  intro U hU p u x hu hx hp
  have he : N.ToPoint U p x := ⟨u,hu,hp.mono fun _ h => h.1⟩
  have hs := (sample_tend hb major_ft hr.1 he).const_mul r
  have hf := ((hu.norm.pow 4).const_add (r^4)).const_mul (opticalCost J)
  refine (hs.eventually_lt hf ?_).mono fun _ h => h.le
  have hw := (zoom_spec h.cal.one).2.2.2.1
  have hw' : 0 < width J := by linarith
  have ht := (h.opt U hU).all hr x
  have hq := moment_weight hr.1 (norm_nonneg x)
  have hr' := hr.1
  change r*N.signal U r x < _
  unfold opticalCost
  have hz : 0 < r^4+‖x‖^4 := by positivity
  linear_combination r*ht + width J*hq + hz

lemma Scales.lower_modes (h : N.Scales J K γ c ρ) (hb : N.Bottom)
    (hr : 0 < r) (hu : ratio J * r ≤ 1) :
    ∀ᶠ i in atTop, ∀ p ∈ mesh (N.src i).d (center γ r) (ρ*r),
      8*c*r^3 ≤ sample (N.valid i).pos.1 (minor (loss J)) r (four p (N.src i).probe) (N.omega i) := by
  let P (i : ℕ) (p : AddChar (N.src i).G ℂ) (_ : Plane) :=
    8*c*r^3 ≤ sample (N.valid i).pos.1 (minor (loss J)) r (four p (N.src i).probe) (N.omega i)
  have hh := N.uniform_mesh (center γ r) (ρ*r) P (by
    intro U hU p u x ht hx hp
    have he : N.ToPoint U p x := ⟨u,ht,hp.mono fun _ h => h.1⟩
    have hs := sample_tend hb (F:=minor (loss J)) (minor_time _) hr he
    have hc := h.cal.cpos
    have hv : 8*c*r^3 < 14*c*r^3 := by gcongr; norm_num
    exact hs.eventually (le_mem_nhds (hv.trans_le (h.good hU hr hu (Or.inl hx)))))
  filter_upwards [hh] with i hi
  intro p hp
  obtain ⟨x,hx,hx'⟩ := mesh_iff.mp hp
  exact hi p x hx hx'

end BulkNet

end Holsm
