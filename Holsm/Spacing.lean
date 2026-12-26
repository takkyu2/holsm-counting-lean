module

public import Holsm.SpinOrbit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E} {D : ℕ} {g b : ℝ}

omit [FiniteDimensional ℂ E] in
/-- The contrapositive of the divisor law gives an eigenvalue strictly
inside the next interval, even if b is not a spectral value. -/
lemma next_level (law : ∀ t, vacant H t g → D ∣ finrank ℂ (levels H (Iic t)))
    (h : ¬ D ∣ finrank ℂ (levels H (Iic b))) :
    ∃ e ∈ Ioo b (b+g), ∃ x : E, x ≠ 0 ∧ H x = (e:ℂ) • x := by
  by_contra hn
  apply h
  apply law
  intro x hx e he
  exact or_iff_not_imp_left.mpr fun hl => le_of_not_gt fun hu =>
    hn ⟨e,⟨lt_of_not_ge hl,hu⟩,x,hx,he⟩

/-- Count from any nonempty initial interval. No choice of a sorted
list of eigenvalues, or of a basis in a degenerate level, is needed. -/
lemma count_steps (hs : IsSelfAdjoint H) (hg : 0 < g)
    (law : ∀ t, vacant H t g → D ∣ finrank ℂ (levels H (Iic t)))
    (hb : 0 < finrank ℂ (levels H (Iic b))) {h : ℝ} (hh : 0 ≤ h) :
    min D (finrank ℂ (levels H (Iic b)) + ⌊h/g⌋₊) ≤ finrank ℂ (levels H (Iic (b+h))) := by
  let d := fun t => finrank ℂ (levels H (Iic t))
  have hm : Monotone d := fun _ _ he =>
    Submodule.finrank_mono (levels_mono _ (Iic_subset_Iic.mpr he))
  have step (t : ℝ) (ht : b ≤ t) (hl : d t < D) : d t < d (t+g) := by
    obtain ⟨e,he,x,hx,hev⟩ := next_level (b:=t) law
      (fun hd => (not_le.mpr hl) (Nat.le_of_dvd (hb.trans_le (hm ht)) hd))
    apply Submodule.finrank_lt_finrank_of_lt
    refine ⟨levels_mono _ (Iic_subset_Iic.mpr (le_add_of_nonneg_right hg.le)),fun hu => ?_⟩
    have hm' := hu (level_mem (show e ∈ Iic (t+g) from he.2.le) hev)
    exact hx (inner_self_eq_zero.mp (levels_orth hs hm' hev (not_le.mpr he.1)))
  have num (n : ℕ) : min D (d b+n) ≤ d (b+n*g) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc b]
      by_cases hl : d (b+n*g) < D
      · have hlt := step (b+n*g) (le_add_of_nonneg_right (by positivity)) hl
        omega
      · exact (min_le_left ..).trans ((le_of_not_gt hl).trans (hm (le_add_of_nonneg_right hg.le)))
  exact (num ⌊h/g⌋₊).trans (hm (add_le_add_right
    ((le_div_iff₀ hg).mp (Nat.floor_le (div_nonneg hh hg.le))) b))

end

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]

/-- Spectral spacing and cumulative count lower bound with the actual rank at any starting cut. -/
theorem spacing (A : Model σ ι) {D : ℝ} (hd : 0 < D) :
    ∃ C L₀ : ℝ, 0 < C ∧ 1 < L₀ ∧
    ∀ (X : Torus A) (N : ℤ), NoWrap X.p.q (side X.p.G/D) → L₀ ≤ side X.p.G →
      let H := X.sectorH N
      let g := C * Real.log (side X.p.G)/side X.p.G
      ∀ b : ℝ, let d := finrank ℂ (levels H (Iic b))
      (¬ orbitSize X.p.G N ∣ d → ∃ e ∈ Ioo b (b+g), ∃ x : X.space N, x ≠ 0 ∧ H x = (e:ℂ) • x) ∧
      (0 < d → ∀ h ≥ (0:ℝ), min (orbitSize X.p.G N) (d + ⌊h/g⌋₊) ≤
        finrank ℂ (levels H (Iic (b+h)))) := by
  obtain ⟨C,L,hC,_,hl⟩ := orbit A hd
  refine ⟨C,max 2 L,hC,lt_max_of_lt_left (by norm_num),?_⟩
  intro X N hn hL
  have hs : 1 < side X.p.G := (lt_max_of_lt_left (by norm_num : (1:ℝ) < 2)).trans_le hL
  have hg := div_pos (mul_pos hC (Real.log_pos hs)) (side_pos X.p.G)
  have hw := hl X N hn ((le_max_right ..).trans hL)
  have hdv := fun b h => (hw b h).1.2.1
  exact fun _ => ⟨next_level hdv,fun h _ hh => count_steps (slice_herm _ X.herm) hg hdv h hh⟩

end Spin

end Holsm
