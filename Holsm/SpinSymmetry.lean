module

public import Holsm.Slice
public import Holsm.SiteShift

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {N : ℤ}

lemma commute_adjoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {X Q : Op E} (hq : IsSelfAdjoint Q) (h : Commute Q X) :
    Commute Q (star X) := by
  have ht := congrArg star h.eq
  rw [star_mul,star_mul,hq.star_eq] at ht
  exact ht.symm

namespace Torus

variable (X : Torus A)

lemma Q_self : IsSelfAdjoint X.Q := by
  change star _ = _
  simp only [Q,totalQ,star_sum,charge_star]

lemma atom_shift (a : ι) (z i : X.p.G) :
    U σ z * atom A X.p a i = atom A X.p a (z+i) * U σ z :=
  shift_onSites z (point i) (A.n a)

lemma term_shift (z i : X.p.G) :
    U σ z * X.interaction i = X.interaction (z+i) * U σ z := by
  have hh : shiftBy z (X.cluster i) = X.cluster (z+i) :=
    Function.Embedding.ext fun j => (add_assoc z i (X.p.q j)).symm
  rw [interaction,interaction,shift_onSites,hh]

lemma Q_shift (z : X.p.G) : Commute X.Q (U σ z) := by
  symm
  change U σ z * X.Q = X.Q * U σ z
  simp only [Q,totalQ,Finset.mul_sum,Finset.sum_mul,X.atom_shift]
  exact Finset.sum_congr rfl fun i _ =>
    Equiv.sum_comp (Equiv.addLeft z) (fun j => atom A X.p i j * U σ z)

lemma H_shift (z : X.p.G) : Commute X.H (U σ z) := by
  symm
  change U σ z * X.H = X.H * U σ z
  simp only [H,bulk,Finset.mul_sum,Finset.sum_mul,X.term_shift]
  exact Equiv.sum_comp (Equiv.addLeft z) (fun j => X.interaction j * U σ z)

lemma Q_atom (a : ι) (i : X.p.G) : Commute X.Q (atom A X.p a i) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ =>
    charge_abelian A X.p _ _ _ _

lemma Q_term (a : Room A X.p J) (i : X.p.G) : Commute X.Q (X.interaction i) :=
  (a.conserve i).symm

def localTerm (N : ℤ) (i : X.p.G) := slice (X.space N) (X.interaction i)
def orbital (N : ℤ) (a : ι) (i : X.p.G) := slice (X.space N) (atom A X.p a i)
def charge (N : ℤ) (i : X.p.G) := ∑ a, X.orbital N a i

lemma H_eq (N : ℤ) : bulk (X.localTerm N) = X.sectorH N := by
  simp only [sectorH,H,bulk,localTerm,map_sum]

lemma Q_eq (N : ℤ) : totalQ (X.charge N) = (N:ℝ) • 1 := by
  calc
    _ = slice (X.space N) (∑ i, totalQ (atom A X.p i)) := by
      simp only [charge,orbital,totalQ,map_sum]
      exact Finset.sum_comm
    _ = _ := slice_fixed X.Q N

lemma translation (N : ℤ) : Translations (X.T N) := by
  have h := rep σ X.p.G
  constructor
  · intro z
    have hs := commute_adjoint X.Q_self (X.Q_shift z)
    rw [T]
    constructor
    · rw [← slice_star,← slice_mul _ (X.Q_shift z),(h.unit z).1,slice_one]
    · rw [← slice_star,← slice_mul _ hs,(h.unit z).2,slice_one]
  · rw [T,h.zero,slice_one]
  · intro z w
    rw [T,T,T,h.add,slice_mul _ (X.Q_shift w)]

lemma homogeneous (a : Room A X.p J) (N : ℤ) (z i : X.p.G) :
    X.T N z * X.localTerm N i = X.localTerm N (z+i) * X.T N z := by
  rw [T,localTerm,localTerm,← slice_mul _ (X.Q_term a i),← slice_mul _ (X.Q_shift z),
    X.term_shift]

lemma covariance (N : ℤ) (a : ι) (z i : X.p.G) :
    X.T N z * X.orbital N a i = X.orbital N a (z+i) * X.T N z := by
  rw [T,orbital,orbital,← slice_mul _ (X.Q_atom a i),← slice_mul _ (X.Q_shift z),
    X.atom_shift]

lemma orbital_rot (N : ℤ) (a : ι) (i : X.p.G) :
    rot (X.orbital N a i) (2*Real.pi) = 1 := by
  rw [orbital,slice_rot (X.Q_atom a i) (charge_star ..),charge_rot,slice_one]

lemma orbital_comm (N : ℤ) (a b : ι) (i j : X.p.G) :
    Commute (X.orbital N a i) (X.orbital N b j) :=
  slice_comm (charge_abelian ..) (X.Q_atom a i) (X.Q_atom b j) N

end Torus

end Spin

end Holsm
