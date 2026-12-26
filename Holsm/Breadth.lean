module

public import Holsm.PeriodArea

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l : G → Site} {u v : Site} {x y : G} {R : ℝ}

lemma split_site (u : Site) (t : ℕ) (h : t ≤ spanSize u) :
    ∃ v : Site, spanSize v ≤ t ∧ spanSize (u-v) ≤ spanSize u - t := by
  let c (z : ℤ) := max (-(t:ℤ)) (min (t:ℤ) z)
  refine ⟨(c u.1,c u.2),?_⟩
  simp only [spanSize,Prod.fst_sub,Prod.snd_sub,c] at *
  omega

namespace Shortest

lemma at_dist (s : Shortest q l) (t : ℕ) (ht : (t:ℝ) ≤ ‖disp l‖) :
    ∃ x, ‖disp l x‖ = (t:ℝ) := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun x => ‖disp l x‖)
    Finset.univ_nonempty
  have h₀ : ‖disp l‖ ≤ ‖disp l x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun y => hx y (Finset.mem_univ _))
  have ht' : t ≤ spanSize (l x) := Nat.cast_le (α:=ℝ) |>.mp (by rw [span_size]; exact ht.trans h₀)
  obtain ⟨v,hv,hu⟩ := split_site _ _ ht'
  have h₁ : ‖disp l (q v)‖ ≤ (t:ℝ) := (s.short _).trans (by rw [← span_size];exact_mod_cast hv)
  have h₂ : ‖disp l (q (l x-v))‖ ≤ ‖disp l x‖ - (t:ℝ) := by
    refine (s.short _).trans ?_
    rw [disp,← span_size,← span_size,← Nat.cast_sub ht']
    exact_mod_cast hu
  have h₃ := s.plus (q (l x-v)) (q v)
  rw [← map_add,sub_add_cancel,s.section'] at h₃
  exact ⟨_,le_antisymm h₁ (by linarith)⟩

omit [Fintype G] in
lemma separated (s : Shortest q l) (x : G) (u : Site) :
    |‖disp l (x+q u)‖-‖disp l x‖| ≤ ‖xy u‖ :=
  (s.diff x (q u)).trans (s.short u)

/-- Place disjoint radius-n squares along a geodesic. -/
lemma wide (s : Shortest q l) {n : ℕ} (hn : 1 ≤ (n:ℝ)) (h : NoWrap q (4*n)) :
    (n:ℝ) ≤ side G ∧ (n:ℝ)/5 ≤ breadth (disp l) := by
  classical
  let D := ‖disp l‖
  have hp : 0 < (n:ℝ) := by linarith
  let m := ⌊D/(4*n)⌋₊+1
  have h₀ : (1:ℝ) ≤ m := by simp [m]
  have h₁ : D/(4*n) ≤ m := by
    simpa only [m,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (D/(4*n))).le
  have he (j : Fin m) : ∃ x, ‖disp l x‖ = 4*n*(j.val:ℝ) := by
    have hj : (j.val:ℝ) ≤ D/(4*n) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)).trans (Nat.floor_le (by unfold D; positivity))
    rw [← Nat.cast_ofNat (n:=4),← Nat.cast_mul,← Nat.cast_mul]
    apply s.at_dist
    push_cast
    exact (le_div_iff₀' (by positivity)).mp hj
  choose x hx using he
  let f : Fin m × Site → G := fun z => x z.1 + q z.2
  have hi : Set.InjOn f (↑((Finset.univ : Finset (Fin m)) ×ˢ squareZ (n:ℝ)) : Set (Fin m × Site)) := by
    rintro ⟨i,u⟩ hi ⟨j,v⟩ hj hh
    have hu : ‖xy u‖ ≤ (n:ℝ) := mem_square.mp (Finset.mem_product.mp hi).2
    have hv : ‖xy v‖ ≤ (n:ℝ) := mem_square.mp (Finset.mem_product.mp hj).2
    change x i + q u = x j + q v at hh
    have h₁ := abs_le.mp ((s.separated (x i) u).trans hu)
    have h₂ := abs_le.mp ((s.separated (x j) v).trans hv)
    rw [hh,hx] at h₁
    rw [hx] at h₂
    have hij : i = j := by
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with ha|ha|ha
      · have hb : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast ha
        exfalso
        linarith [mul_le_mul_of_nonneg_left hb hp.le]
      · exact ha
      · have hb : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast ha
        exfalso
        linarith [mul_le_mul_of_nonneg_left hb hp.le]
    subst j
    rw [h.injective (add_left_cancel hh) (by linarith)]
  have hc := Finset.card_le_card_of_injOn f (t:=Finset.univ)
    (fun _ _ => Finset.mem_univ _) hi
  rw [Finset.card_product,Finset.card_univ,Finset.card_univ,Fintype.card_fin] at hc
  have ha : (m:ℝ)*(n:ℝ)^2 ≤ vol G :=
    (mul_le_mul_of_nonneg_left (card_square hp.le).1 (Nat.cast_nonneg m)).trans
      (by rw [vol,← Nat.cast_mul];exact_mod_cast hc)
  have hb : (n:ℝ)^2 ≤ vol G := (le_mul_of_one_le_left (sq_nonneg _) h₀).trans ha
  refine ⟨by nlinarith [side_sq G,side_pos G],?_⟩
  rw [breadth,le_div_iff₀ (by positivity)]
  have ht : D ≤ (m:ℝ)*(4*n) := (div_le_iff₀ (by positivity)).mp h₁
  change (n:ℝ)/5*(1+D) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left ht hp.le]

end Shortest

end Holsm
