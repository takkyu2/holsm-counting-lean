module

public import Holsm.Static

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- Only static, bounded-region observables are used at fixed n,R.
The order inside the thermodynamic limit is volume, radius, time cutoff. -/
abbrev LocalTests := ℕ → ℝ → ℝ → Plane → ℕ → ℝ

def localLimit (X : LocalTests) (F : ℝ → Plane → ℝ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Plane, v = axis ∨ v = north →
    ∀ ε > (0:ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ i in atTop,
      |X n R r (t • v) i - F r v*t^2| ≤ ε*t^2

def localBM (X : LocalTests) : Prop :=
  ∃ F, localLimit X F ∧ ∃ K > (0:ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
    r/K ≤ F r axis ∧ F r axis ≤ K*r ∧ F r north ≤ K*r

def compatible (s : ℕ → Source) (W : Readout s) (X : LocalTests) : Prop :=
  ∀ r > (0:ℝ), ∀ q : Plane, ∀ ε > (0:ℝ), ∀ n : ℕ,
    ∀ᶠ R : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      let S := mesh (s i).d q δ
      let y := (∑ p ∈ S, W r q i p)/(S.card:ℝ)
      (1-(15/16:ℝ)^n)*y - ε ≤ X n R r q i ∧ X n R r q i ≤ y + ε ∧ 0 < (S.card:ℝ)

variable {s : ℕ → Source} {W : Readout s} {X : LocalTests} {F : ℝ → Plane → ℝ}

lemma eventual_approx (y : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (15/16:ℝ)^n*(|y|+ε) ≤ ε/4 := by
  have hh : Tendsto (fun n : ℕ => (15/16:ℝ)^n*(|y|+ε)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num)).mul_const (|y|+ε)
  exact hh.eventually (ge_mem_nhds (by positivity))

lemma normalize_average {x y a ε : ℝ} (ha : 0 < a) :
    |x-a*y| ≤ a*ε ↔ |x/a-y| ≤ ε := by
  rw [show x-a*y = a*(x/a-y) by rw [mul_sub,mul_div_cancel₀ _ ha.ne'],
    abs_mul,abs_of_pos ha,mul_le_mul_iff_of_pos_left ha]

lemma compat_bound {y a b ε k : ℝ} (he : 0 < ε) (hk : 0 ≤ k) (hu : 0 < 1-k)
    (hh : k*(|y|+ε) ≤ ε/4)
    (h : (1-k)*b - ε/4 ≤ a ∧ a ≤ b+ε/4) :
    (|a-y| ≤ ε/4 → |b-y| ≤ ε) ∧ (|b-y| ≤ ε/4 → |a-y| ≤ ε) := by
  have hc := mul_le_mul_of_nonneg_left (le_abs_self y) hk
  rw [abs_le,abs_le,abs_le,abs_le]
  constructor
  · intro ha
    constructor
    · linarith
    apply sub_le_iff_le_add.mpr
    apply le_of_mul_le_mul_left _ hu
    linarith
  · intro hb
    have hb' : k*b ≤ k*(|y|+ε) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self y]) hk
    constructor <;> linarith

lemma compatible.equivalence (a : compatible s W X) :
    localLimit X F ↔ matsubaraLimit s W F := by
  constructor
  · intro h
    filter_upwards [h,self_mem_nhdsWithin] with r hr hp
    intro v hv ε he
    filter_upwards [hr v hv (ε/4) (by positivity),self_mem_nhdsWithin] with t ht ht'
    change 0 < t at ht'
    have hε : 0 < ε*t^2 := by positivity
    obtain ⟨n,hn,hk,hn'⟩ := (ht.and ((eventual_approx (F r v*t^2) hε).and (eventually_ge_atTop 32))).exists
    obtain ⟨R,hR,hR'⟩ := (hn.and (a r hp (t • v) _ (show 0 < ε*t^2/4 by positivity) n)).exists
    filter_upwards [hR'] with δ hd
    filter_upwards [hR,hd] with i hi hx
    exact (normalize_average hx.2.2).mpr
      ((compat_bound hε (by positivity : 0 ≤ (15/16:ℝ)^n)
        (lt_of_lt_of_le (by norm_num) (approx_rel n hn')) hk ⟨hx.1,hx.2.1⟩).1
          (hi.trans_eq (by ring)))
  · intro h
    filter_upwards [h,self_mem_nhdsWithin] with r hr hp
    intro v hv ε he
    filter_upwards [hr v hv (ε/4) (by positivity),self_mem_nhdsWithin] with t ht ht'
    change 0 < t at ht'
    have hε : 0 < ε*t^2 := by positivity
    filter_upwards [eventual_approx (F r v*t^2) hε,eventually_ge_atTop 32] with n hk hn
    filter_upwards [a r hp (t • v) _ (show 0 < ε*t^2/4 by positivity) n] with R hR
    obtain ⟨δ,hd,hd'⟩ := (ht.and hR).exists
    filter_upwards [hd,hd'] with i hi hx
    exact (compat_bound hε (by positivity : 0 ≤ (15/16:ℝ)^n)
      (lt_of_lt_of_le (by norm_num) (approx_rel n hn)) hk ⟨hx.1,hx.2.1⟩).2
        (((normalize_average hx.2.2).mp hi).trans_eq (by ring))

lemma compatible.bm (a : compatible s W X) : localBM X ↔ BM34 s W := by
  unfold localBM BM34
  exact exists_congr fun _ => and_congr a.equivalence Iff.rfl

end Holsm
