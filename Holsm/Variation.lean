module

public import Holsm.SquarePeriod
public import Holsm.Competitor

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open ContinuousLinearMap

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {r : Representation σ F} {X X' Y Y' : Op F} {t : Site}

variable {f : I ↪ Site} (u : Operation (Spins σ I))
variable (r : Representation σ F) (d : Spaced p f)

namespace Operation

lemma readout_delta (g : K ↪ Site) (B : Op (Spins σ K))
    (h : Set.InjOn p.q ↑(touch g f)) :
    ∑ c, (u.readout r g B c d - ⟪r.v,r.π g B r.v⟫_ℂ) =
      ∑ z ∈ touch f g, (⟪r.v,(u.atPoint r f).act (r.π (move z g) B) r.v⟫_ℂ -
        ⟪r.v,r.π (move z g) B r.v⟫_ℂ) := by
  let S := touch g f
  let U := S.image p.q
  have he (c : p.G) (_ : c ∈ Finset.univ) (hc : c ∉ U) :
      u.readout r g B c d - ⟪r.v,r.π g B r.v⟫_ℂ = 0 := by
    rw [readout,u.batch_bare r d _ _ (fun z hz hq => hc (Finset.mem_image.mpr ⟨z,hz,hq⟩))]
    exact sub_self _
  rw [← Finset.sum_subset (Finset.subset_univ U) he,show U = (touch g f).image p.q from rfl,
    Finset.sum_image h]
  refine Finset.sum_bij' (fun z _ => -z) (fun z _ => -z) (fun _ hz => touches_neg.mp hz)
    (fun _ hz => touches_neg.mp hz) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
  intro z hz
  have ha := u.equivariant (move z f) (Representation.Along.localOp r g B (-z))
  rw [← move_add,neg_add_cancel,move_zero] at ha
  rw [readout,u.batch_one r d _ h z hz,ha.expect,r.same]

lemma vary (g : K ↪ Site) (B : Op (Spins σ K)) (h : Set.InjOn p.q ↑(touch g f)) :
    (vol p.G:ℂ) * ((u.trial r d).value g B - ⟪r.v,r.π g B r.v⟫_ℂ) =
    ⟪r.v,(u.atPoint r f).act (∑ z ∈ touch f g, r.π (move z g) B) r.v⟫_ℂ -
    ⟪r.v,(∑ z ∈ touch f g, r.π (move z g) B) r.v⟫_ℂ := by
  have hv : (vol p.G:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (vol_pos _).ne'
  change (vol p.G:ℂ) * (((vol p.G)⁻¹:ℝ) * (∑ c, u.readout r g B c d) - _) = _
  rw [mul_sub,Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ hv,one_mul]
  have he := u.readout_delta r d g B h
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  rw [map_sum,sum_apply,sum_apply,inner_sum,inner_sum,vol,Complex.ofReal_natCast]
  exact he

omit [DecidableEq I] in
lemma coloring (f : I ↪ Site) (A : Model σ ι) :
    ∃ p : Period, Spaced p f ∧ Set.InjOn p.q ↑(touch (inc A.S) f) := by
  obtain ⟨p,h⟩ := period_injective (sites f ∪ touch (inc A.S) f)
  refine ⟨p,fun i j he => f.injective (h ?_ ?_ he),fun _ hx _ hy he => h ?_ ?_ he⟩
  · exact Finset.mem_union_left _ (in_sites f i)
  · exact Finset.mem_union_left _ (in_sites f j)
  · exact Finset.mem_union_right _ hx
  · exact Finset.mem_union_right _ hy

/-- No finite local quantum operation can decrease the sum of the energies
of the bonds that it meets. -/
theorem variational (f : I ↪ Site) (h : r.minimum A) :
    energy (r.localH A f) r.v ≤ energy ((u.atPoint r f).act (r.localH A f)) r.v := by
  obtain ⟨p,d,hi⟩ := coloring f A
  have ht := congrArg Complex.re (u.vary r d (inc A.S) A.h hi)
  rw [Complex.re_ofReal_mul,Complex.sub_re,Complex.sub_re] at ht
  exact sub_nonneg.mp (ht ▸ mul_nonneg (vol_pos p.G).le (sub_nonneg.mpr (h (u.trial r d))))

end Operation

end Spin

end Holsm
