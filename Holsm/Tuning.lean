module

public import Holsm.Sparse

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace BulkNet

abbrev Actions (N : BulkNet) := ∀ i, (N.src i).G → Op (N.src i).E

def Periodic (N : BulkNet) (T : N.Actions) (k : N.Modes) := ∀ i, Sector (N.src i) (T i) (k i)

def shell (E δ : ℝ) := Ioo ((1-δ)*E) ((1+δ)*E)

def coneWidth (ρ : ℝ) {ε : ℝ} (w : Band ε) := ρ/(8*w.b)

structure Tuning (J : ℝ) {ε : ℝ} (w : Band ε) (E δ b r : ℝ) (m : ℕ) : Prop where
  gt : b ≤ m
  unit : r ∈ Ioc (0:ℝ) 1
  small : ratio J*r ≤ 1
  scale : ((m:ℝ)+1) * (8*w.b*r) = E
  thin : E + 2*(w.b*r) < (1+δ)*E

variable {J K γ c ρ E δ b ε r : ℝ} {w : Band ε} {m n : ℕ} {x : Plane}

lemma tune (hj : 1 ≤ J) (w : Band ε) (he : 0 < E) (hδ : 0 < δ) (b : ℝ) :
    ∃ m r, Tuning J w E δ b r m := by
  have hb := w.win.1.trans_le w.win.2.1
  obtain ⟨m,hm⟩ := exists_nat_gt (max b (max (ratio J*E/(8*w.b)) (1/δ)))
  obtain ⟨hm₁,hm'⟩ := max_lt_iff.mp hm
  obtain ⟨hm₂,hm₃⟩ := max_lt_iff.mp hm'
  let r := E / (((m:ℝ)+1)*(8*w.b))
  have hr : 0 < r := by unfold r; positivity
  have hs : ((m:ℝ)+1)*(8*w.b*r) = E := by unfold r; field_simp
  have hu : ratio J*r ≤ 1 := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity : 0 < 8*w.b)).mp hm₂]
  have ht := (ratio_spec hj).1
  refine ⟨m,r,hm₁.le,⟨hr,by nlinarith⟩,hu,hs,?_⟩
  have hv := (div_lt_iff₀ hδ).mp hm₃
  have hz : 2 < δ*((m:ℝ)+1)*8 := by linarith
  have hh := mul_lt_mul_of_pos_right hz (mul_pos hb hr)
  linarith only [hh,congrArg (δ*·) hs]

lemma Tuning.start (h : Tuning J w E δ b r m) (he : 0 < E) :
    E/2 + ((m:ℝ)+1)*(2*(w.b*r)) ≤ E := by linarith [h.scale]

lemma Tuning.shift (h : Tuning J w E δ b r m) (hx : ‖x‖ ≤ coneWidth ρ w * E) :
    ‖((m:ℝ)+1)⁻¹ • x‖ ≤ ρ*r := by
  have hb := w.win.1.trans_le w.win.2.1
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact hx.trans_eq (by rw [coneWidth,← h.scale]; field_simp)

lemma volume_large (N : BulkNet) : Tendsto (fun i => vol (N.src i).G) atTop atTop := by
  simpa only [Function.comp_def,side_sq] using
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp N.large

lemma Screen.nonneg {N : BulkNet} {d : ℝ} (s : Screen N r w d) (i : ℕ) : 0 ≤ s.margin i := by
  have ha := cost_positive N s.hr.1 w
  have hb := s.hd
  have hc := (norm_nonneg _).trans (s.commute_keep 0 0 i)
  unfold margin
  positivity

lemma get_budget {R rate : ℝ} (hr : 0 ≤ R) (hp : 0 < rate) :
    ∃ D, ∀ err ≥ 0, Budget (R^2) (rate^2) ((rate+R)*err) D := by
  let D := max 1 ((4*R^2+1)/rate^2)
  have hd : (4*R^2+1)/rate^2 ≤ D := le_max_right _ _
  exact ⟨D,fun _ he => ⟨le_max_left _ _,sq_nonneg _,by positivity,by positivity,
    (div_le_iff₀' (by positivity)).mp hd⟩⟩

end BulkNet

end Holsm
