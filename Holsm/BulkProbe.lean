module

public import Holsm.StateModel
public import Holsm.RadiusLimit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [Fintype G]

lemma meter_additive {H : Op E} (h : IsSelfAdjoint H) (C J : G → Op E) (s : ℝ) :
    (∑ x, meter h (C x) (∑ i, J i) (J x) s) =
      meter h (∑ i, C i) (∑ i, J i) (∑ i, J i) s := by
  simp only [meter,← mult_apply,map_sum,bracket,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_sub_distrib,← Finset.smul_sum]

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (r : Representation σ F)
open Ward

namespace Torus
variable (X : Torus A)

def current (v : Plane) (x : X.p.G) :=
  onSites σ (X.cluster x) (flow A v (fun _ => True))

def contact (v : Plane) (x : X.p.G) :=
  onSites σ (X.cluster x) (contactAt A v (fun _ => True))

/-- Uniform unmasked response in the finite-volume restriction of the
plane state. Both currents are total currents. Divide by volume once. -/
def signal (s : ℝ) (v : Plane) :=
  let Y := ∑ i, X.current v i
  energy (r.π (cell X.p 0) (meter X.herm (∑ i, X.contact v i) Y Y s)) r.v / vol X.p.G

def part (a : Room A X.p J) (R s : ℝ) (v : Plane) :=
  kubo X.p.d a.term a.herm (atom A X.p) Finset.univ (2*J) A.ρ (r.evalAt (cell X.p 0)) R s v

lemma unconfined (a : Room A X.p J) (x : X.p.G) (s : ℝ) (v : Plane) :
    anchored X.p.d a.term a.herm (polarization X.p.d (atom A X.p) Finset.univ (2*J) A.ρ v)
      ‖X.p.d‖ s x =
    meter X.herm (X.contact v x) (∑ i, X.current v i) (X.current v x) s := by
  have hs (y) := a.local_flow (show J ≤ 2*J by linarith [a.size.pos])
    Finset.univ v y (m:=fun _ => True) (by simp)
  have hp : patch X.p.d x ‖X.p.d‖ = Finset.univ := by
    ext i
    exact patch_iff.trans (iff_of_true (norm_le_pi_norm _ _) (Finset.mem_univ _))
  have hh : fragmentOf X.p.d a.term x ‖X.p.d‖ = X.H := by
    rw [fragment_eq,hp]
    rfl
  have hm (Z) (hZ : IsSelfAdjoint Z) (hz : Z = X.H) :
      ∀ U B C, meter hZ U B C s = meter X.herm U B C s := by subst Z; intros; rfl
  rw [anchored,hm _ _ hh,hp]
  simp only [(hs _).1,(hs _).2]
  rfl

lemma entire (a : Room A X.p J) (s : ℝ) (v : Plane) :
    X.part r a ‖X.p.d‖ s v = X.signal r s v := by
  rw [part,kubo_mean a.grid]
  simp only [X.unconfined a,← Complex.re_sum,← map_sum,meter_additive]
  rfl

end Torus

end Spin

end Holsm
