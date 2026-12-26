module

public import Holsm.MeanFamilies

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

structure Cold (N : BulkNet) (U : Ultrafilter ℕ) (v : N.Vector) : Prop where
  bound : ∀ i, ‖v i‖ ≤ 1
  energy_zero : Tendsto (fun i => energy (N.src i).K (v i)) (U : Filter ℕ) (𝓝 0)

lemma cold_omega (N : BulkNet) (hU : (U : Filter ℕ) ≤ atTop) : N.Cold U N.omega :=
  ⟨fun i => (N.valid i).unit.le,N.cold.mono_left hU⟩

def residual (N : BulkNet) (v : N.Vector) (f : ℝ → ℂ) (r : ℝ) (i : ℕ) :=
  ‖fun x => discrepancy (N.valid i).pos.1 f r ((N.src i).probe x) (v i)‖

variable {f g : ℝ → ℂ}

lemma Cold.disc (h : N.Cold U v) (hr : 0 < r) (hf : fastTime f C) :
    Tendsto (N.residual v f r) (U : Filter ℕ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc := hf.1
  have hj := N.jpos
  have hh : Tendsto (fun t : ℝ => C/(1+t)^16 * (N.J*2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => 1+t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    simpa using (tendsto_const_nhds (x:=C) |>.div_atTop
      ((tendsto_pow_atTop (by decide : 16 ≠ 0)).comp ht)).mul_const (N.J*2)
  obtain ⟨t,ht,hB⟩ := (eventually_ge_atTop (0:ℝ) |>.and (hh.eventually (gt_mem_nhds hε))).exists
  change C/(1+t)^16 * (N.J*2) < ε at hB
  have hx : Tendsto (fun i => C*(N.J*Real.sqrt (2*(t/r)*energy (N.src i).K (v i))) +
      C/(1+t)^16*(N.J*2)) (U : Filter ℕ) (𝓝 (C/(1+t)^16*(N.J*2))) := by
    simpa using ((((h.energy_zero.const_mul (2*(t/r))).sqrt.const_mul N.J).const_mul C).add_const
      (C/(1+t)^16*(N.J*2)))
  filter_upwards [hx.eventually (gt_mem_nhds hB)] with i hi
  rw [dist_zero_right,residual,Real.norm_of_nonneg (norm_nonneg _)]
  have hp := (N.valid i).pos.2 (v i)
  refine lt_of_le_of_lt ?_ hi
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun x =>
    fast_discrepancy hf (N.valid i).pos (h.bound i) ((N.src i).probe_bound (N.valid i) x) hr ht)

def impact (N : BulkNet) (v : N.Vector) (F : ℝ → ℝ) (r : ℝ) (i : ℕ)
    (p : AddChar (N.src i).G ℂ) :=
  |energy (signed (N.valid i).pos.1 F r (four p (N.src i).probe)) (v i) -
    sample (N.valid i).pos.1 F r (four p (N.src i).probe) (v i)|

def shiftError (N : BulkNet) (v : N.Vector) (f : ℝ → ℂ) (r : ℝ) (i : ℕ)
    (p : AddChar (N.src i).G ℂ) :=
  |r*energy (watch (N.valid i) r f p) (v i) -
    sample (N.valid i).pos.1 (fun z => ‖f z‖^2) r (four p (N.src i).probe) (v i)|

def costAvg (N : BulkNet) (A : ∀ i, AddChar (N.src i).G ℂ → ℝ) (i : ℕ) :=
  (∑ p, A i p)/vol (N.src i).G

structure Rare (N : BulkNet) (U : Ultrafilter ℕ)
    (A : ∀ i, AddChar (N.src i).G ℂ → ℝ) : Prop where
  nn : ∀ i p, 0 ≤ A i p
  zero : Tendsto (N.costAvg A) (U : Filter ℕ) (𝓝 0)

lemma Rare.add {A B : ∀ i, AddChar (N.src i).G ℂ → ℝ} (h : N.Rare U A) (k : N.Rare U B) :
    N.Rare U (A+B) := by
  refine ⟨fun i p => add_nonneg (h.nn i p) (k.nn i p),?_⟩
  unfold costAvg
  simpa only [costAvg,Pi.add_apply,Finset.sum_add_distrib,add_div,zero_add] using h.zero.add k.zero

lemma Cold.each (h : N.Cold U v) (i : ℕ) (x : (N.src i).G) : ‖(N.src i).probe x (v i)‖ ≤ N.J :=
  (((N.src i).probe x).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (h.bound i)).trans ((N.src i).probe_bound (N.valid i) x))

lemma disc_le (v : N.Vector) (f : ℝ → ℂ) (r : ℝ) (i : ℕ) (x : (N.src i).G) :
    ‖discrepancy (N.valid i).pos.1 f r ((N.src i).probe x) (v i)‖ ≤ N.residual v f r i :=
  norm_le_pi_norm (fun x => discrepancy (N.valid i).pos.1 f r ((N.src i).probe x) (v i)) x

lemma Cold.impact (h : N.Cold U v) (hr : 0 < r) (hf : finiteTime (fun z => (F z:ℂ))) :
    N.Rare U (N.impact v F r) := by
  obtain ⟨C,hf⟩ := hf.fast
  let f (z : ℝ) := (F z:ℂ)
  let g (z : ℝ) := (F (-z):ℂ)
  have hg : fastTime g C := by
    have ht : g = flipF f := by funext x; simp [flipF,f,g]
    rw [ht]; exact hf.flip
  let u (i) := N.residual v f r i + N.residual v g r i
  have hu : Tendsto u (U : Filter ℕ) (𝓝 0) := by
    unfold u
    simpa only [add_zero] using (h.disc hr hf).add (h.disc hr hg)
  refine ⟨fun _ _ => abs_nonneg _,?_⟩
  have hb : Tendsto (fun i => 2*r*N.J*u i) (U : Filter ℕ) (𝓝 0) := by
    simpa using hu.const_mul (2*r*N.J)
  refine squeeze_zero (fun i => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (vol_pos _).le) (fun i => ?_) hb
  rw [costAvg,div_le_iff₀' (vol_pos _)]
  exact mean_signed (N.valid i).pos.1 hr ((N.src i).probe_star (N.valid i)) (h.each i)
    (fun x => (disc_le v f r i x).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (fun x => (disc_le v g r i x).trans (le_add_of_nonneg_left (norm_nonneg _)))
    N.jpos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))

lemma Cold.watch (h : N.Cold U v) (hr : 0 < r) (hf : fastTime g C) (hg : ∀ z, ‖g z‖ ≤ 1) :
    N.Rare U (N.shiftError v g r) := by
  let u (i) := N.residual v g r i + N.residual v (flipF g) r i
  have hu : Tendsto u (U : Filter ℕ) (𝓝 0) := by
    unfold u
    simpa only [add_zero] using (h.disc hr hf).add (h.disc hr hf.flip)
  refine ⟨fun _ _ => abs_nonneg _,?_⟩
  have hb : Tendsto (fun i => 2*r*(2*N.J*u i + u i^2)) (U : Filter ℕ) (𝓝 0) := by
    simpa using ((hu.const_mul (2*N.J)).add (hu.pow 2)).const_mul (2*r)
  refine squeeze_zero (fun i => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (vol_pos _).le) (fun i => ?_) hb
  rw [costAvg,div_le_iff₀' (vol_pos _)]
  exact mean_forward (N.valid i).pos.1 hr ((N.src i).probe_star (N.valid i)) (h.each i)
    (fun x => (disc_le v g r i x).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (fun x => (disc_le v (flipF g) r i x).trans (le_add_of_nonneg_left (norm_nonneg _)))
    N.jpos.le (add_nonneg (norm_nonneg _) (norm_nonneg _)) hg

end BulkNet

end Holsm
