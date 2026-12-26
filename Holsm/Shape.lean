module

public import Holsm.Layout
public import Holsm.LocalChart

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l l' : G → Site} {x : G} {u v w : Site} {R D : ℝ}
variable {G' : Type} [AddCommGroup G'] [Fintype G']
variable {q' : Site →+ G'} {m : G' → Site} {D' : ℝ}

structure Shape {G : Type} [AddCommGroup G] [Fintype G]
    (q : Site →+ G) (J : ℝ) : Prop where
  surj : Function.Surjective q
  one : 1 ≤ J
  size : 8 ≤ side G/J
  period : NoWrap q (side G/J)

namespace Shape

variable {J : ℝ}

lemma diam (p : Shape q J) (s : Shortest q l) : 1+‖disp l‖ ≤ 40*J*side G := by
  have hs := side_pos G
  have hj := zero_lt_one.trans_le p.one
  have hb := (s.width p.period p.size).1
  rw [breadth,le_div_iff₀ (by positivity),div_div,div_mul_eq_mul_div,div_le_iff₀
    (by positivity),← side_sq] at hb
  exact le_of_mul_le_mul_left (hb.trans_eq (by ring)) hs

lemma length (p : Shape q J) (a : Nearest q l) (x : G) : ‖xy (l x)‖ ≤ 80*J*side G := by
  obtain ⟨z,hz⟩ := shortest_exists p.surj
  linarith [a.norm_le hz x,p.diam hz]

lemma coord (p : Shape q J) (a : Nearest q l) (z : Site) (hz : z ∈ region l) :
    ‖xy z‖ ≤ 80*J*side G := by
  rw [← a.mem.mp hz]
  exact p.length a _

lemma large (p : Shape q J) : 1 ≤ side G := by
  have hj := zero_lt_one.trans_le p.one
  linarith [(le_div_iff₀ hj).mp p.size,p.one]

lemma edge (p : Shape q J) (a : Nearest q l) (hr : 0 ≤ R) :
    ((border (region l) R).card:ℝ) ≤ 1288*R*J*side G := by
  have ht := one_le_mul_of_one_le_of_one_le p.one p.large
  exact (a.border_bound (p.coord a) hr).trans (by
    linarith [mul_le_mul_of_nonneg_left ht hr])

lemma area (p : Shape q J) (p' : Shape q' J) (a : Nearest q l) (b : Nearest q' m) :
    vol G' - (starts q l m).card * vol G ≤ 206080*J^2*side G*side G' := by
  have ht := one_le_mul_of_one_le_of_one_le p'.one p'.large
  have hj := zero_lt_one.trans_le p.one
  have hs := side_pos G
  exact (lay_loss a b (p.length a) (p'.length b)).trans
    (by linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ J*side G by positivity)])

end Shape

open Classical in
def cutSites (l : G → Site) (R : ℝ) := Finset.univ.filter (fun x => l x ∈ border (region l) R)

omit [AddCommGroup G] in
lemma cut_iff : x ∈ cutSites l R ↔ l x ∈ border (region l) R := by
  classical
  simp [cutSites]

lemma cut_size {J : ℝ} (p : Shape q J) (a : Nearest q l) (hr : 0 ≤ R) :
    ((cutSites l R).card:ℝ) ≤ 1288*R*J*side G := by
  have h := Finset.card_le_card_of_injOn l
    (show MapsTo l ↑(cutSites l R) ↑(border (region l) R) from fun _ hx => cut_iff.mp hx)
    (Function.LeftInverse.injective a.section').injOn
  exact (Nat.cast_le.mpr h).trans (p.edge a hr)

lemma uncut (a : Nearest q l) (hx : x ∉ cutSites l R) (hu : ‖xy u‖ ≤ R) :
    l (x+q u) = l x + u := by
  have hb : l x + u ∈ region l := by
    by_contra hn
    exact hx (cut_iff.mpr (in_border.mpr ⟨a.owns _,u,hu,hn⟩))
  simpa only [map_add,a.section'] using a.mem.mp hb

omit [Fintype G'] in
lemma uncut_place (a : Nearest q l) (hx : x ∉ cutSites l R) (hu : ‖xy u‖ ≤ R)
    (q' : Site →+ G') (y : G') :
    place q' l y (x+q u) = place q' l y x + q' u := by
  rw [place,uncut a hx hu,map_add,← add_assoc,place]

end Holsm
