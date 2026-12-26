module

public import Holsm.Model

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}

lemma point_natural {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (f : I ↪ K) (i : I) (X : Op (Spins σ Unit)) :
    onSites σ f (onSites σ (point i) X) = onSites σ (point (f i)) X := by
  rw [onSites_nested]
  rfl

lemma charge_star (A : Model σ ι) (p : Period) (a : ι) (x : p.G) :
    star (atom A p a x) = atom A p a x := by
  rw [atom,← map_star,A.charge]

lemma charge_rot (A : Model σ ι) (p : Period) (a : ι) (x : p.G) :
    rot (atom A p a x) (2*Real.pi) = 1 := by
  rw [atom,← phi_rot,A.integral,map_one]

lemma charge_abelian (A : Model σ ι) (p : Period) (a b : ι) (x y : p.G) :
    Commute (atom A p a x) (atom A p b y) := by
  by_cases h : x = y
  · subst y
    exact (A.comm a b).map (onSites σ (point x))
  exact onSites_commute _ _ (fun _ _ => h) _ _

lemma charge_int (A : Model σ ι) (p : Period) :
    rot (∑ a, totalQ (atom A p a)) (2*Real.pi) = 1 := by
  apply integral_sum (n:=fun a => totalQ (atom A p a))
  · exact fun i => integral_sum (charge_rot A p i) (charge_abelian A p i i)
  intro i j
  exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    charge_abelian A p _ _ _ _

namespace Room

variable (a : Room A p J)

lemma herm (x : p.G) : star (a.term x) = a.term x := by rw [term,← map_star,A.herm]

lemma bound (x : p.G) : ‖a.term x‖ ≤ J := (phi_norm _ _).trans a.size.energy

lemma disjoint (x y : p.G) (h : 2*J < sep p.d x y) : Commute (a.term x) (a.term y) := by
  apply onSites_commute
  intro i j he
  change x+p.q i = y+p.q j at he
  have hu : x-y = p.q (j.val-i.val) := by rw [map_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm ..))
  rw [sep,hu] at h
  have hh := p.shortest.short (j.val-i.val)
  rw [xy_sub] at hh
  exact (not_lt.mpr (hh.trans ((norm_sub_le ..).trans
    (by linarith [a.size.support i,a.size.support j])))) h

lemma off (i : ι) (x y : p.G) (h : J < sep p.d x y) :
    Commute (a.term x) (atom A p i y) := by
  apply onSites_commute
  intro k _ he
  change x+p.q k = y at he
  subst y
  rw [a.grid.sep_symm,sep,add_sub_cancel_left] at h
  exact (not_lt.mpr ((p.shortest.short _).trans (a.size.support k))) h

/-- Conservation of the finite-volume total follows by splitting into
the image of the interaction cluster and the complementary sites. -/
lemma conserve (x : p.G) : Commute (a.term x) (∑ i, totalQ (atom A p i)) := by
  let f := a.cluster x
  let Y := Finset.univ.image f
  have he (i) : totalQ (atom A p i) =
      (∑ u, atom A p i (f u)) + ∑ z ∈ Yᶜ, atom A p i z := by
    rw [totalQ,← Finset.sum_add_sum_compl Y]
    rw [show Y = Finset.univ.image f from rfl, Finset.sum_image f.injective.injOn]
  simp only [he,Finset.sum_add_distrib]
  apply Commute.add_right
  · have hh := A.law.map (onSites σ f)
    simp only [map_sum,point_natural] at hh
    exact hh
  · apply Commute.sum_right
    intro i _
    apply Commute.sum_right
    intro z hz
    apply onSites_commute
    intro u _ h
    exact (Finset.mem_compl.mp hz) (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,h⟩)

lemma orbitals : Orbitals p.d a.term (atom A p) (2*J) := by
  have h : J ≤ 2*J := by linarith [a.size.one]
  exact ⟨a.grid.increase h,a.herm,charge_star A p,fun i => (a.bound i).trans h,
    fun i _ => (phi_norm _ _).trans ((a.size.amount i).trans h),a.disjoint,
    fun i x y ht => a.off i x y (h.trans_lt ht),charge_abelian A p,a.conserve,charge_int A p⟩

end Room

end Spin

end Holsm
