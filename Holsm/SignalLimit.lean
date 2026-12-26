module

public import Holsm.ProbeError

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (r : Representation σ F)
open Ward
variable {D s R : ℝ} {v : Plane} {X : ℕ → Torus A}

def Torus.localSignal (X : Torus A) (J R s : ℝ) (v : Plane) :=
  if a : Room A X.p J then X.part r a R s v else 0

lemma Growing.local_tendsto (hx : Growing X D) (h : Bounds A J) (hd : D ≤ J)
    (hR : 0 ≤ R) (s : ℝ) (v : Plane) :
    Tendsto (fun i => (X i).localSignal r J R s v) atTop (𝓝 (r.uniform A R s v)) := by
  let C := 1288*(R+J)*J*(2*‖A.test R (A.window R) s v‖)
  have ht : Tendsto (fun i => C/side (X i).p.G) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx.size
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hx.regular h hd,(hx.size.atTop_div_const h.pos).eventually
    (eventually_ge_atTop (3*(R+J))),ht.eventually (gt_mem_nhds he)] with i a hi hi'
  have c : Unrolled A (X i).p J R := ⟨a.room,hR,a.space.mono hi⟩
  rw [Torus.localSignal,dite_eq_left a.room,Real.dist_eq]
  exact ((X i).fixed_error r a c s v).trans_lt hi'

lemma Growing.bounds (hx : Growing X D) (h : Bounds A J) (hd : D ≤ J)
    (hs : 0 < s) (hv : ‖v‖ = 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ i in atTop,
      |(X i).signal r s v - (X i).localSignal r J R s v| ≤ ε := by
  have hj : 0 < 2*J := by linarith [h.pos]
  have hl : J ≤ 2*J := by linarith
  filter_upwards [Ward.entire hj (h.atoms.trans hl) (fun a => (h.offset a).trans hl)
    hv hs he] with R hR
  filter_upwards [hx.regular h hd,hx.size.eventually (eventually_ge_atTop (R*pad (2*J)))]
    with i a hi
  let p : RegionBlock F ι := { block r a.room with inside := Finset.univ }
  have ha : Orbitals p.d p.h p.B (2*J) := a.room.orbitals
  have hh := hR (p.observe r.v ha r.unit) (p.uncut r.v) hi
  have ht (S : ℝ) : (X i).part r a.room S s v =
      inBox (p.observe r.v ha r.unit) A.ρ S s v := p.uncut_test r.v ha r.unit _ _ _ _
  rw [Torus.localSignal,dite_eq_left a.room,← (X i).entire r a.room,ht,ht]
  exact hh

/-- Unmasked full-current formula. First fix the frequency. Both the
periodic approximation and the centered finite patch converge to the
same value, without stationarity or an optical hypothesis. -/
theorem Growing.kubo_limits (hx : Growing X D) (hs : 0 < s) (hv : ‖v‖ = 1) :
    ∃ L, Tendsto (fun i => (X i).signal r s v) atTop (𝓝 L) ∧
      Tendsto (fun R => r.uniform A R s v) atTop (𝓝 L) := by
  obtain ⟨J,hd,h⟩ := bounds_exist A D
  exact radius_limit (fun _ hR => hx.local_tendsto r h hd hR s v) fun _ he =>
    hx.bounds r h hd hs hv he

end Spin

end Holsm
