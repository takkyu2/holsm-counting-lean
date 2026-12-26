module

public import Holsm.Flow

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

open Real
variable {J L T g : ℝ} {k : ℕ}

lemma tail_limit : ∀ᶠ L : ℝ in atTop, exp (-(L/64)) ≤ 1/L^16 := by
  have ht : Tendsto (fun x : ℝ => x/64) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 16).comp ht).const_mul (64^16)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const one_pos,eventually_gt_atTop (0:ℝ)] with x hx hx'
  rw [le_div_iff₀ (by positivity)]
  change 64^16*((x/64)^16 * exp (-(x/64))) < 1 at hx
  exact (show exp (-(x/64))*x^16 = 64^16*((x/64)^16 * exp (-(x/64))) by ring).trans_le hx.le

lemma enough_averages (hL : 1 ≤ L) (hk : 32*log L ≤ k) : L^16 ≤ (2:ℝ)^k := by
  have hl : 0 < L := by linarith
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) k)]

lemma flow_small (hJ : 0 < J) (hL : 48 ≤ L) (hjl : J ≤ L) (hT : 0 < T)
    (hk : 32*log L ≤ k) (ht : (1+speed J J J)*(k*T) ≤ L/64)
    (he : exp (-(L/64)) ≤ 1/L^16) :
    flowError J (L^2) L T k ≤ 1/L^8 := by
  have hl : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hv : 0 < speed J J J := by unfold speed; positivity
  have ht' : (k:ℝ)*T ≤ L := by nlinarith [mul_nonneg hv.le (show 0 ≤ (k:ℝ)*T by positivity)]
  have he' : exp (speed J J J*(k*T) - L/32) ≤ 1/L^16 :=
    (exp_le_exp.mpr (by nlinarith [show 0 ≤ (k:ℝ)*T by positivity] :
      speed J J J*(k*T) - L/32 ≤ -(L/64))).trans he
  have hk' := enough_averages h1 hk
  unfold flowError tailBound
  calc
    _ ≤ (2*(L^2*L/L^16)+2*(L^2*(L^2*(2*L^2*(1/L^16)))*L)) * (2*4) := by
      gcongr
      exact pi_lt_four.le
    _ = 16/L^13 + 32/L^9 := by field_simp; ring
    _ ≤ 16/L^9 + 32/L^9 := by gcongr; norm_num
    _ = 48/L^9 := by ring
    _ ≤ L/L^9 := by gcongr
    _ = _ := by field_simp

def gapConstant (J : ℝ) := 64*132*(1+speed J J J)

/-- The bounds fed to finite_winding are consequences of the cutoff gap. -/
theorem choose_scales (hj : 0 < J) :
    ∀ᶠ L : ℝ in atTop, 64*J ≤ L ∧ ∀ g : ℝ,
      gapConstant J * log L / L ≤ g → ∃ (T r : ℝ) (k M : ℕ), 0 < T ∧ 4 ≤ T*g ∧
      0 < r ∧ r ≤ 1/4 ∧ L^2*(2*flowError J (L^2) L T k) ≤ r/2 ∧
      6*(L^2*J)*(2*r + M*flowError J (L^2) L T k) ≤ g/2 ∧ 4*(L^2*J) < M*g := by
  filter_upwards [eventually_ge_atTop (48:ℝ),eventually_gt_atTop (100*J),tail_limit,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with L hL hb he hlog
  have hl : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hv : 0 < speed J J J := by unfold speed; positivity
  refine ⟨by linarith,fun g hg => ?_⟩
  have hg' := (div_le_iff₀ hl).mp hg
  unfold gapConstant at hg'
  have hg0 : 1/L ≤ g := (div_le_iff₀ hl).mpr (by nlinarith)
  have hg1 : 0 < g := lt_of_lt_of_le (by positivity) hg0
  let T := 4/g
  let k := ⌈32*log L⌉₊
  let M := ⌈L^4⌉₊
  have ht : 0 < T := by unfold T; positivity
  have hk : (k:ℝ) ≤ 33*log L := by
    have hh : (k:ℝ) < 32*log L+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hkm : (1+speed J J J)*(k*T) ≤ L/64 := by
    unfold T
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hg1 (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ 1+speed J J J by positivity)]
  have hE := flow_small hj hL (by linarith) ht (Nat.le_ceil _) hkm he
  have hm : (M:ℝ) ≤ 2*L^4 := by
    have hh : (M:ℝ) < L^4+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_pow₀ h1 (n:=4)]
  have hs : 4 ≤ L^4 := by linarith [le_self_pow₀ h1 (by decide : 4 ≠ 0)]
  refine ⟨T,1/L^4,k,M,ht,by unfold T; rw [div_mul_cancel₀ _ hg1.ne'],by positivity,
    by gcongr,?_,?_,?_⟩
  · calc
      _ ≤ L^2*(2*(1/L^8)) := by gcongr
      _ = 2/L^6 := by field_simp
      _ ≤ _ := by
        have h2 : 4 ≤ L^2 := by nlinarith
        field_simp
        nlinarith
  · have hm' : (M:ℝ)*flowError J (L^2) L T k ≤ 2/L^4 := by
      calc
        _ ≤ (M:ℝ)*(1/L^8) := by gcongr
        _ ≤ 2*L^4*(1/L^8) := by gcongr
        _ = _ := by field_simp
    calc
      _ ≤ 6*(L^2*J)*(2*(1/L^4) + 2/L^4) := by gcongr
      _ = 24*J/L^2 := by field_simp; ring
      _ ≤ (1/L)/2 := by field_simp; linarith
      _ ≤ _ := by gcongr
  · calc
      _ < L^4*(1/L) := by field_simp;linarith
      _ ≤ (M:ℝ)*g := mul_le_mul (Nat.le_ceil _) hg0 (by positivity) (by positivity)

end Holsm
