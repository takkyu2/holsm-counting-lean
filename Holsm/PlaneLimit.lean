module

public import Holsm.RimAverage

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {x y : p.G} {z t w : Site} {R : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (r : Representation σ F)

namespace Exhaustion

variable (e : Exhaustion A J M)

def observations (r : Representation σ F) (e : Exhaustion A J M) : UniformTests :=
  fun R s v i => Ward.kubo (e.P i).d (e.regular i).room.term (e.regular i).room.herm
    (atom A (e.P i)) (core (e.P i) J) M A.ρ
    (fun X => ⟪r.v,r.π (cell (e.P i) 0) X r.v⟫_ℂ) R s v

/-- At fixed R the only loss relative to a uniform field is its area
fraction. No macroscopic assumption on an edge response is used. -/
theorem fixed (h : 0 ≤ R) (s : ℝ) (v : Plane) :
    Tendsto (observations r e R s v) atTop (𝓝 (fraction J * r.uniform A R s v)) := by
  let Y := fun i => ((core (e.P i) J).card:ℝ)/vol (e.P i).G * r.uniform A R s v
  obtain ⟨C,hc,hb⟩ := r.read_bound A R s v
  have ht := (e.thin r (R+J) (by linarith [e.ctl.size.pos])).mul_const (2*C)
  rw [zero_mul] at ht
  have hd : Tendsto (fun i => observations r e R s v i - Y i) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ ht
    filter_upwards [e.grow.eventually (eventually_ge_atTop (30*(R+J)))] with i hi
    have h₁ : Clear A (e.P i) J R := ⟨e.regular i,h,hi⟩
    have h₂ : J ≤ M := by linarith [e.ctl.large,e.ctl.size.pos]
    rw [observations,h₁.average r h₂]
    exact mask_error r (e.regular i).room h hc hb
  have he : Tendsto Y atTop (𝓝 (fraction J * r.uniform A R s v)) := e.ratio.mul_const _
  simpa only [sub_add_cancel,zero_add] using hd.add he

theorem optical {r : Representation σ F} (h : r.metallic A) : opticalBM (observations r e) := by
  obtain ⟨L,hl,hf⟩ := h
  apply (hl.scale (fraction_pos e.ctl.size.pos)).optical
  filter_upwards [hf] with s hs
  intro v hv ε hε
  have he : 0 < ε/2 := by positivity
  filter_upwards [eventually_ge_atTop 0,Metric.tendsto_nhds.mp ((hs v hv).const_mul (fraction J))
    _ he] with R hR hh
  filter_upwards [Metric.tendsto_nhds.mp (e.fixed r hR s v) _ he] with i hi
  rw [Real.dist_eq] at hh hi
  exact (abs_sub_le _ _ _).trans ((add_le_add hi.le hh.le).trans_eq (by ring))

def medium {r : Representation σ F} (h : r.minimum A) (hb : r.metallic A) : Medium where
  F := F
  ι := ι
  κ := Fin 3
  p i := block r (e.regular i).room
  v := r.v
  ρ := A.ρ
  w := barycentric A.ρ
  z i := (e.P i).z
  J := M
  admissible i := admissible h (e.regular i) e.ctl (e.enough i)
  rule i := (e.regular i).room.stencil.increase (by linarith [e.ctl.large,e.ctl.size.pos])
  large := e.large
  wide := e.wide
  regular := e.thin r
  optical := e.optical hb

end Exhaustion

end Spin

end Holsm
