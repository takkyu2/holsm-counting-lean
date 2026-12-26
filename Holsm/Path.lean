module

public import Holsm.Energy

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap Module

namespace Holsm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {S W : Submodule ℂ E} {P Q B U F R : Op E} {s t : ℝ} {d : ℕ}

lemma map_dimension (S : Submodule ℂ E) (B : Op E)
    (h : ∀ x ∈ S, B x = 0 → x = 0) :
    finrank ℂ S ≤ finrank ℂ (S.map B.toLinearMap) := by
  let f : S →ₗ[ℂ] S.map B.toLinearMap := (B.toLinearMap.comp S.subtype).codRestrict _
    (fun x => Submodule.mem_map.mpr ⟨x,x.property,rfl⟩)
  refine LinearMap.finrank_le_finrank_of_injective (f:=f) ?_
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply h _ (S.sub_mem x.property y.property)
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val he

lemma rank_bound (B : Op E) (hm : ∀ x ∈ S, B x ∈ W)
    (h : ∀ x ∈ S, B x = 0 → x = 0) : finrank ℂ S ≤ finrank ℂ W := by
  refine (map_dimension S B h).trans (Submodule.finrank_mono ?_)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
  exact hm _ hx

/-- Vectors have exact momentum, and are close to the moving subspace. -/
def Feasible (P Q : Op E) (s : ℝ) (d : ℕ) : Prop :=
  ∃ S : Submodule ℂ E, d ≤ finrank ℂ S ∧ ∀ x ∈ S,
    Q x = x ∧ ‖(1-P) x‖ ≤ s * ‖x‖

lemma improve (hB : IsStarProjection B) (hq : Q*Q=Q) (hn : ‖Q‖ ≤ 1)
    (hc : ‖bracket B Q‖ ≤ s/2) (hs : 0 ≤ s) (hs' : s ≤ 1/4)
    (he : ‖P-B‖ ≤ 1/4) (h : Feasible P Q s d) : Feasible B Q s d := by
  obtain ⟨S,hd,hm⟩ := h
  have hi (x) (hx : x ∈ S) : ‖x‖/2 ≤ ‖(Q*B) x‖ := by
    have hf : ‖x - B x‖ ≤ ‖x‖/2 := by
      have hb := (P-B).le_opNorm x
      change ‖P x - B x‖ ≤ _ at hb
      have hp : ‖x - P x‖ ≤ _ := (hm x hx).2
      have ha := norm_add_le (x-P x) (P x-B x)
      rw [sub_add_sub_cancel] at ha
      linarith [mul_le_mul_of_nonneg_right he (norm_nonneg x),
        mul_le_mul_of_nonneg_right hs' (norm_nonneg x)]
    have ht := (Q.le_opNorm (x-B x)).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
    rw [map_sub,(hm x hx).1,← eval_mul] at ht
    linarith [norm_sub_norm_le x ((Q*B) x)]
  refine ⟨S.map (Q*B).toLinearMap,hd.trans (map_dimension _ _ ?_),?_⟩
  · intro x hx hz
    have hh := hi x hx
    rw [hz,norm_zero] at hh
    exact norm_le_zero_iff.mp (by linarith)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
  change Q ((Q*B) x) = (Q*B) x ∧ ‖(1-B) ((Q*B) x)‖ ≤ s * ‖(Q*B) x‖
  constructor
  · rw [← eval_mul,← mul_assoc,hq]
  · have ha : (1-B)*(Q*B) = -(bracket B Q*B) := by
      rw [bracket,sub_mul,one_mul,sub_mul,mul_assoc Q B B,hB.isIdempotentElem.eq,
        neg_sub,mul_assoc]
    rw [← eval_mul,ha,neg_apply,norm_neg]
    refine ((bracket B Q*B).le_opNorm x).trans ?_
    have hb := (pcontract' hB _).trans hc
    linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg x),
      mul_le_mul_of_nonneg_left (hi x hx) hs]

theorem across {L : ℝ → Op E} (hl : Continuous L) (ht : 0 ≤ t)
    (hp : ∀ u ∈ Icc 0 t, IsStarProjection (L u))
    (hq : Q*Q=Q) (hn : ‖Q‖ ≤ 1)
    (hc : ∀ u ∈ Icc 0 t, ‖bracket (L u) Q‖ ≤ s/2)
    (hs : 0 ≤ s) (hs' : s ≤ 1/4) (h : Feasible (L 0) Q s d) : Feasible (L t) Q s d := by
  have he : Feasible (L 0) Q s d ↔ Feasible (L t) Q s d := by
    refine (isPreconnected_Icc (a:=0) (b:=t)).induction₂
      (fun u v => Feasible (L u) Q s d ↔ Feasible (L v) Q s d) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ hh => hh.symm)
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    intro u hu
    have hnear : ∀ᶠ v in 𝓝[Icc 0 t] u, ‖L v - L u‖ < 1/4 := by
      have hh : Continuous (fun v => ‖L v - L u‖) := (hl.sub continuous_const).norm
      exact (hh.continuousWithinAt (x:=u)).eventually (gt_mem_nhds (by simp))
    filter_upwards [hnear,self_mem_nhdsWithin] with v hv hv'
    exact ⟨improve (hp _ hv') hq hn (hc _ hv') hs hs' ((norm_sub_rev _ _).le.trans hv.le), improve (hp _ hu) hq hn (hc _ hu) hs hs' hv.le⟩
  exact he.mp h

def moved (F P : Op E) := F * P * star F

lemma moved_proj (hf : F ∈ unitary (Op E)) (hp : IsStarProjection P) :
    IsStarProjection (moved F P) := by
  constructor
  · change (F*P*star F)*(F*P*star F) = F*P*star F
    rw [← uconj_mul hf,hp.isIdempotentElem.eq]
  · change star (F*P*star F) = F*P*star F
    simp only [star_mul,star_star,hp.isSelfAdjoint.star_eq,mul_assoc]

omit [FiniteDimensional ℂ E] in
lemma no_loss (h : ∀ y, ‖y‖ = 1 → P y = y → 2*s < ‖P (U y)‖)
    {y : E} (hy : P y = y) : 2*s*‖y‖ ≤ ‖P (U y)‖ := by
  by_cases hz : y = 0
  · simp [hz]
  have hn := h ((‖y‖ : ℂ)⁻¹ • y) (norm_smul_inv_norm hz) (by rw [map_smul,hy])
  rw [map_smul,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_eq_div,lt_div_iff₀ (norm_pos_iff.mpr hz)] at hn
  exact hn.le

lemma path_end (hp : IsStarProjection P)
    (hf : F ∈ unitary (Op E)) (hr : R ∈ unitary (Op E)) (he : R*F=U)
    (hs : 0 < s) (hs' : s ≤ 1/4)
    (hu : ∀ y, ‖y‖ = 1 → P y = y → 2*s < ‖P (U y)‖)
    (hend : ∀ x, Q x = x → P (R x) ∈ W)
    (hh : Feasible (moved F P) Q s d) : d ≤ finrank ℂ W := by
  obtain ⟨S,hd,hm⟩ := hh
  refine hd.trans (rank_bound (P*R) (fun x hx => hend x (hm _ hx).1) ?_)
  intro x hx hz
  let y := P (star F x)
  have hdist : ‖x-F y‖ ≤ s*‖x‖ := (hm x hx).2
  have h0 := norm_sub_norm_le x (F y)
  rw [uiso hf] at h0
  have h1 := no_loss hu (pfix hp (star F x))
  change 2*s*‖y‖ ≤ ‖P (U y)‖ at h1
  have hn := pnorm hp (R (x-F y))
  rw [uiso hr,map_sub,map_sub,← eval_mul R,he,← eval_mul,hz,zero_sub,norm_neg] at hn
  by_contra hne
  have hn' : 3*‖x‖/4 ≤ ‖y‖ := by linarith [mul_le_mul_of_nonneg_right hs' (norm_nonneg x)]
  nlinarith [mul_pos hs (norm_pos_iff.mpr hne),mul_le_mul_of_nonneg_left hn' hs.le]

end Holsm
