module

public import Holsm.ConvexPressure

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {ω : Invariant σ}
variable {D : ℝ} {X : ℕ → Torus A}

lemma Torus.entropy_from_count (Y : Torus A) {q : ℤ} {u e B : ℝ}
    (he : 0 ≤ e) (hb : 0 < B) (hc : B ≤ Real.log (Y.count q e (u*vol Y.p.G))) :
    B / vol Y.p.G ≤ Y.entropy u := by
  have hw : band Y.K (sector Y.Q q) e (u*vol Y.p.G) ≤ levels Y.K (Icc 0 (u*vol Y.p.G)) :=
    inf_le_left.trans (levels_mono _ (Icc_subset_Icc he le_rfl))
  have hp : 0 < Y.count q e (u*vol Y.p.G) := by
    apply lt_of_le_of_ne (Nat.cast_nonneg _)
    intro h
    rw [count,← h,Real.log_zero] at hc
    exact (not_lt.mpr hc) hb
  exact div_le_div_of_nonneg_right (hc.trans (Real.log_le_log hp (Nat.cast_le.mpr
    (Submodule.finrank_mono hw)))) (vol_pos _).le

theorem state_entropy [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧ ∀ X : ℕ → Torus A, Growing X D → ∀ u ∈ Ioc (0:ℝ) u₀,
      (↑(c*u^((3:ℝ)/4)) : EReal) ≤ liminf (fun i => ((X i).entropy u : EReal)) atTop := by
  obtain ⟨a,c,B,u₀,ha,hc,_,hu,he⟩ := state_count h hb hd
  refine ⟨c,u₀,hc,hu,fun X hx u hup => le_liminf_of_le (h:= ?_)⟩
  filter_upwards [hx.shape,hx.size.eventually (eventually_ge_atTop (B/u))] with i hi hl
  obtain ⟨q,hq⟩ := he (X i) hi u hup ((div_le_iff₀ hup.1).mp hl)
  have hv := vol_pos (X i).p.G
  have hu' := hup.1
  have ha' := ha.1
  apply EReal.coe_le_coe
  refine le_trans ?_ ((X i).entropy_from_count (by positivity) (by positivity) hq)
  rw [mul_right_comm, mul_div_cancel_right₀ _ hv.ne']

theorem state_equilibrium [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) :
    ∃ P : ℝ → ℝ,
      (∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
        Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))) ∧
      ConvexOn ℝ (Ici (0:ℝ)) P ∧
      ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀,
        c*T^4 ≤ P T-P 0 ∧
        c*T^3 ≤ derivWithin P (Iio T) T ∧
        derivWithin P (Iio T) T ≤ derivWithin P (Ioi T) T ∧
        ∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D →
          (↑(c*T^3) : EReal) ≤ liminf (fun i => ((X i).gibbs T : EReal)) atTop := by
  obtain ⟨P,hP,c,T₀,hc,ht,hT⟩ := state_pressure h hb
  obtain ⟨d,Y,hY⟩ := regular_sequence A
  have hv := convex_limit (hP d Y hY)
  refine ⟨P,hP,hv,c,T₀,hc,ht,fun T h₀ => ?_⟩
  have hp := h₀.1
  have hl : c*T^3 ≤ (P T-P 0)/T := (le_div_iff₀ hp).mpr (by
    rw [mul_assoc,← pow_succ]; exact hT T h₀)
  obtain ⟨_,_,he,hf⟩ := pressure_slopes hv hp
  refine ⟨hT T h₀,hl.trans he,hf,fun D X hx => ?_⟩
  have hs := ((hP D X hx T hp.le).sub (hP D X hx 0 le_rfl)).div_const T
  have he' := (EReal.tendsto_coe.mpr hs).liminf_eq
  apply (EReal.coe_le_coe hl).trans
  rw [← he']
  refine liminf_le_liminf ?_
  exact Eventually.of_forall fun i => EReal.coe_le_coe ((div_le_iff₀ hp).mpr (by
    linarith only [(X i).support hp (le_refl (0:ℝ))]))

end Spin

end Holsm
