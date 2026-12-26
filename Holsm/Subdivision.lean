module

public import Holsm.Screen

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}
variable {ε d : ℝ} {w : Band ε} {s : Screen N r w d}

lemma op_bounds (hr : r ∈ Ioc (0:ℝ) 1) (w : Band ε) (hf : finiteTime (fun z => (F z:ℂ))) :
    ∃ B D : ℝ, 0 < B ∧ ∀ (p q : N.Modes) (i : ℕ),
      ‖N.op F r q i‖ ≤ B ∧
      ‖bracket (N.monitor r w p i) (N.op F r q i)‖ ≤ D / side (N.src i).G := by
  obtain ⟨C,hC⟩ := hf.fast
  let M := max (max C w.C) 1
  have ht : fastTime (fun _ => 1) M := fastTime.const.inc (le_max_right _ _)
  have hf' : fastTime (fun z => (F z:ℂ)) M := hC.inc ((le_max_left _ _).trans (le_max_left _ _))
  have hw : fastTime w.g M := w.fast.inc ((le_max_right _ _).trans (le_max_left _ _))
  have hj := N.jpos
  have hl := local_cost_pos hj ht.1 hr.1
  have hr' := hr.1
  refine ⟨r*(localCost N.J M r*(98*N.J)),r*quad (localCost N.J M r) N.J,by positivity,?_⟩
  intro p q i
  rw [op,density,spatial_signed (N.valid i),monitor,watch,spatial_forward (N.valid i)]
  constructor
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr'.le]
    exact mul_le_mul_of_nonneg_left (spatial_norm (N.valid i) hr ht hf' _) hr'.le
  · rw [show ∀ X Y : Op (N.src i).E, bracket X ((r:ℂ) • Y) = (r:ℂ) • bracket X Y from
      fun X Y => by simp [bracket,smul_sub],
      norm_smul,Complex.norm_real,Real.norm_of_nonneg hr'.le,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (spatial_pair (N.valid i) hr hw hw ht hf' _ _) hr'.le

lemma Screen.op_error (s : Screen N r w d) (p : N.Modes) (hv : N.Cold U v) (i : ℕ)
    (X : Op (N.src i).E) :
    |energy X (s.left p v i) + energy X (s.right p v i) - energy X (v i)| ≤
      (s.L+s.P)*‖bracket (N.monitor r w p i) X‖ := by
  have hh := N.monitor_herm r w p i
  refine (split_error hh (monitor_norm s.hr w p i) s.split X _ (hv.bound i)).trans ?_
  have hb := s.contract p i
  have hl := (bracket_outer hb.1 X).trans (mul_le_mul_of_nonneg_left (s.lf.comm hh X) zero_le_two)
  have hu := (bracket_outer hb.2 X).trans (mul_le_mul_of_nonneg_left (s.lg.comm hh X) zero_le_two)
  exact (div_le_div_of_nonneg_right (add_le_add hl hu) zero_le_two).trans_eq (by ring)

lemma Screen.field (s : Screen N r w d) (p : N.Modes) (hU : (U : Filter ℕ) ≤ atTop)
    (hv : N.Cold U v) (hf : finiteTime (fun z => (F z:ℂ))) (x : Plane) :
    N.field U (s.left p v) F r x + N.field U (s.right p v) F r x = N.field U v F r x := by
  obtain ⟨q,hq⟩ := N.mode_exists hU x
  obtain ⟨B,D,_,hh⟩ := op_bounds (N:=N) s.hr w hf
  obtain ⟨hl,hu⟩ := s.cold p hU hv
  have ht := ((op_tend hl.bound hf s.hr.1 hq).add (op_tend hu.bound hf s.hr.1 hq)).sub
    (op_tend hv.bound hf s.hr.1 hq)
  have hd : Tendsto (fun i => (s.L+s.P)*(D/side (N.src i).G)) (U : Filter ℕ) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=D)).div_atTop (N.large.mono_left hU)).const_mul (s.L+s.P)
  have hp := add_pos s.lf.1 s.lg.1
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  exact tendsto_nhds_unique ht.abs (squeeze_zero (fun i => abs_nonneg _) (fun i =>
    (s.op_error p hv i (N.op F r q i)).trans
      (mul_le_mul_of_nonneg_left (hh p q i).2 hp.le)) hd)

structure Part (N : BulkNet) (U : Ultrafilter ℕ) (r : ℝ) (v : N.Vector) : Prop
    extends N.Cold U v where
  major : ∀ q : Plane, N.field U v maj r q ≤ N.signal U r q

lemma part_omega (N : BulkNet) (hU : (U : Filter ℕ) ≤ atTop) (r : ℝ) : N.Part U r N.omega :=
  ⟨N.cold_omega hU, fun _ => le_rfl⟩

lemma Screen.parts (s : Screen N r w d) (p : N.Modes) (hU : (U : Filter ℕ) ≤ atTop)
    (hv : N.Part U r v) :
    N.Part U r (s.left p v) ∧ N.Part U r (s.right p v) := by
  obtain ⟨hl,hu⟩ := s.cold p hU hv.toCold
  have hh := s.field p hU hv.toCold major_ft
  exact ⟨⟨hl,fun x => (le_add_of_nonneg_right (hu.nonneg hU s.hr.1 x)).trans
    ((hh x).le.trans (hv.major _))⟩,
    ⟨hu,fun x => (le_add_of_nonneg_left (hl.nonneg hU s.hr.1 x)).trans
      ((hh x).le.trans (hv.major _))⟩⟩

variable {J K γ c ρ : ℝ}

lemma Part.dom (hv : N.Part U r v) (a : N.Scales J K γ c ρ) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : r ∈ Ioc (0:ℝ) 1) : Dom (N.signal U) (N.field U v (minor (loss J))) J K r := by
  obtain ⟨_,hl,hu,_⟩ := ratio_spec a.cal.one
  exact ⟨a.opt U hU,hr,a.cal.big,a.ext U v hv.bound _ hr,fun q =>
    (hv.toCold.abs hU hr.1 hl hu q).trans (mul_le_mul_of_nonneg_left (hv.major q) (by norm_num))⟩

def value (N : BulkNet) (U : Ultrafilter ℕ) (J γ r : ℝ) (v : N.Vector) :=
  coreValue (N.field U v (minor (loss J))) γ r

def nearby (γ r ρ : ℝ) (x : Plane) :=
  ‖x-center γ r‖ ≤ ρ*r ∨ ‖x-(-center γ r)‖ ≤ ρ*r

def threshold (c r : ℝ) := c*r^2/512

lemma Screen.progress (a : N.Scales J K γ c ρ) {w : Band (loss J)}
    (s : Screen N r w (threshold c r)) (hU : (U : Filter ℕ) ≤ atTop)
    (hv : N.Part U r v) (hp : N.ToPoint U p x) (hx : nearby γ r ρ x) :
    N.Part U r (s.left p v) ∧ N.value U J γ r v - 4*c*r^3 ≤ N.value U J γ r (s.left p v) := by
  obtain ⟨hl,hu⟩ := s.parts p hU hv
  have hn := a.cal.near (hu.dom a hU s.hr) hx
  have hb := hu.toCold.forward hU s.hr w hp (fun i => s.high p i (hv.bound i))
  have ht : N.value U J γ r (s.left p v) + N.value U J γ r (s.right p v) =
      N.value U J γ r v := by
    have he := s.field p hU hv.toCold (F:=minor (loss J)) (minor_time _)
    unfold value coreValue
    rw [← he,← he (-center γ r)]
    ring
  refine ⟨hl,?_⟩
  change N.value U J γ r (s.right p v) ≤ _ at hn
  rw [show 128*(r*(2*(threshold c r))) = c*r^3/2 by unfold threshold; ring] at hb
  linear_combination hn + 2 * hb - ht

end BulkNet

end Holsm
