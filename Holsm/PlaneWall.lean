module

public import Holsm.PlaneCell
public import Holsm.Stability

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

/-- A bound fixed once for the local interaction and the allowed shapes. -/
def surfaceRate (A : Model σ ι) (J : ℝ) := 1288*J^2*(1+A.S.card)*(2*J)

namespace Representation

def seam (a : Room A p J) (t : Site) : Seam A p t J → Op F :=
  Sum.elim (fun i => r.atSite A (cell p t i) - r.π (cell p t) (a.term i))
    (fun z => r.atSite A z)

lemma agreement (a : Room A p J) (t : Site) (x : p.G) (hx : x ∉ cutSites p.cut J) :
    r.atSite A (cell p t x) = r.π (cell p t) (a.term x) := by
  have he : (a.cluster x).trans (cell p t) = move (cell p t x) (inc A.S) :=
    Function.Embedding.ext fun i => cell_off p t hx (a.size.support i)
  rw [Room.term,r.nest,he,atSite]

lemma local_decomposition (a : Room A p J) (t : Site) :
    r.localH A (cell p t) = r.π (cell p t) (bulk a.term) + ∑ k, r.seam a t k := by
  rw [localH,← Finset.sum_sdiff (cell_sites p t A),add_comm,bulk,map_sum,
    Fintype.sum_sum_type,← add_assoc]
  have he := repair (cutSites p.cut J) (fun i => r.atSite A (cell p t i))
    (fun i => r.π (cell p t) (a.term i)) (r.agreement a t)
  rw [sites,Finset.sum_image (cell p t).injective.injOn,he]
  exact congrArg (_ + ·) (Finset.sum_coe_sort (fringe p t A) (r.atSite A)).symm

lemma seam_herm (a : Room A p J) (t : Site) (k : Seam A p t J) :
    star (r.seam a t k) = r.seam a t k := by
  rcases k with i | z
  · simp only [seam,Sum.elim_inl,star_sub,r.herm,← map_star,a.herm]
  · exact r.herm _ _

lemma seam_bound (a : Room A p J) (t : Site) (k : Seam A p t J) :
    ‖r.seam a t k‖ ≤ 2*J := by
  rcases k with i | z
  · exact (norm_sub_le ..).trans ((add_le_add (r.bound a.size _)
      ((NonUnitalStarAlgHom.norm_apply_le (r.π (cell p t)) _).trans (a.bound i))).trans_eq
        (two_mul J).symm)
  · exact (r.bound a.size _).trans (by linarith [a.size.pos])

lemma seam_total (a : Regular A p J) (t : Site) :
    (∑ k, ‖r.seam a.room t k‖) ≤ surfaceRate A J*side p.G := by
  have hh := a.size.pos
  have hc : (Fintype.card (Seam A p t J):ℝ) ≤ 1288*J^2 * side p.G * (1+A.S.card) := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,Nat.cast_add]
    have he := Nat.cast_le (α:=ℝ) |>.mpr (fringe_size p t a.size)
    rw [Nat.cast_mul] at he
    refine (add_le_add le_rfl he).trans ?_
    have hb := cut_size a.shape p.nearest hh.le
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) A.S.card)]
  refine (Finset.sum_le_card_nsmul _ _ (2*J) (fun k _ => r.seam_bound a.room t k)).trans ?_
  rw [nsmul_eq_mul,Finset.card_univ]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*J)).trans_eq
    (by unfold surfaceRate; ring)

end Representation

end Spin

end Holsm
