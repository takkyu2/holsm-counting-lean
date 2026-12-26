module

public import Holsm.Macroscopic
public import Holsm.Selector

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma energy_norm (X : Op E) (x : E) : |energy X x| ≤ ‖X‖ * ‖x‖^2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm x (X x)).trans ?_)
  exact (mul_le_mul_of_nonneg_left (X.le_opNorm x) (norm_nonneg _)).trans_eq (by ring)

lemma energy_delta (X Y : Op E) {x : E} (h : ‖x‖ ≤ 1) :
    |energy X x - energy Y x| ≤ ‖X-Y‖ := by
  rw [show energy X x - energy Y x = energy (X-Y) x by
    simp [energy]]
  exact (energy_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) h))

structure Band (ε : ℝ) where
  g : ℝ → ℂ
  a : ℝ
  b : ℝ
  C : ℝ
  pos : 0 < ε
  win : WindowFn g a b
  flat : ∀ z ∈ Icc ε (1/ε), g z = 1
  fast : fastTime g C
  speed : fastTime (freq g) C

lemma Band.exists {ε : ℝ} (hp : 0 < ε) (hu : ε ≤ 1) : Nonempty (Band ε) := by
  obtain ⟨g,hg,hw,hf⟩ := smooth_window hp (hu.trans (one_le_one_div hp hu))
  obtain ⟨C,hc⟩ := hg.fast
  obtain ⟨D,hd⟩ := hg.times.fast
  exact ⟨⟨g,_,_,max C D,hp,hw,hf,hc.inc (le_max_left _ _),hd.inc (le_max_right _ _)⟩⟩

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

variable {D ε : ℝ}

def monitor (N : BulkNet) (r : ℝ) (w : Band ε) (p : N.Modes) : N.Family :=
  fun i => watch (N.valid i) r w.g (p i)

lemma ToPoint.close (hp : N.ToPoint U p x) (hq : N.ToPoint U q x)
    (hr : r ∈ Ioc (0:ℝ) 1) (w : Band ε) :
    Tendsto (fun i => ‖N.monitor r w p i - N.monitor r w q i‖) (U : Filter ℕ) (𝓝 0) := by
  obtain ⟨a,ha,ha'⟩ := hp
  obtain ⟨b,hb,hb'⟩ := hq
  have ht := ((ha.sub hb).norm.const_mul (2*localCost N.J w.C r*(98*N.J)))
  rw [sub_self,norm_zero,mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ ht
  filter_upwards [ha',hb'] with i hi hi'
  rw [monitor,monitor,Holsm.watch,Holsm.watch,spatial_forward (N.valid i),spatial_forward (N.valid i)]
  exact spatial_lip (N.valid i) hr w.fast w.fast hi hi'

lemma Cold.forward (h : N.Cold U v) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : r ∈ Ioc (0:ℝ) 1) (w : Band ε) (hp : N.ToPoint U p x)
    (hd : ∀ i, energy (N.monitor r w p i) (v i) ≤ D) :
    N.field U v (minor ε) r x ≤ 128 * (r*D) := by
  have hf : finiteTime (fun z => (minor ε z:ℂ)) := minor_time _
  obtain ⟨q,hq,ht,hs⟩ := (h.impact hr.1 hf).two (h.watch hr.1 w.fast w.win.2.2.2.1) hU x
  have he := ((((hq.close hp hr w).const_add D).const_mul r).add hs).const_mul 128
  rw [add_zero,add_zero] at he
  refine le_of_tendsto_of_tendsto (h.tend hf hr.1 hq ht) he (Eventually.of_forall fun i => ?_)
  refine (sample_forward (N.valid i).pos hr.1 w.pos w.flat w.win.1 w.win.2.2.1 _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have he' := (le_abs_self _).trans (energy_delta (N.monitor r w q i)
    (N.monitor r w p i) (h.bound i))
  have hb : energy (N.monitor r w q i) (v i) ≤ D + ‖N.monitor r w q i - N.monitor r w p i‖ := by
    linarith only [hd i,he']
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hb hr.1.le) _)
  exact sub_le_iff_le_add'.mp (by
    rw [← neg_sub]
    exact neg_le_abs _)

end BulkNet

end Holsm
