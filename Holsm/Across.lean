module

public import Holsm.Layer

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H Y : Op E} {e f a b R rate err B M : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {v : ι → E} {A : κ → Op E}
variable {G : Type} [AddCommGroup G] {T : G → Op E} {k p : AddChar G ℂ}
variable {D l u : ℝ}

variable {P : Unit → Op E}

lemma padding (hh : IsSelfAdjoint H) (ht : ∀ z, Commute (T z) H)
    (hy : ‖Y‖ ≤ 1) (d : Budget R rate err D)
    (hp : Layer H Y T 0 P a b M R rate err) (he : e ≤ M) (hf : f ≤ e) (hu : e+b < M)
    (hv : Restricted H T v k l e) (hs : Bessel H M v B) (hB : 0 ≤ B)
    {n : ℕ} (hn : e < l+n*a) :
    score Y v ≤ D^n * (err*powerSum v + (countAt H T k (Ioo f M):ℝ)*B) := by
  have he' := d.loss
  have hr := d.cost
  induction n generalizing ι B v l with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hn
    have hz (i) : v i = 0 := levels_empty hh
      (levels_mono H Icc_subset_Ici_self (hv i).1) (hv.upper le_rfl i) hn
    have h0 : score Y v = 0 := by simp [score,hz]
    rw [h0,pow_zero]
    have hw := powerSum_nonneg v
    positivity
  | succ n ih =>
    let w := extend P v
    obtain ⟨hb,hc,hx⟩ := hp.estimates hv he hs hB
    have hw : Restricted H T w k (l+a) (e+b) := by simpa [w] using hp.restrict hv
    have hB' := mul_nonneg hr hB
    have hL := hw.low hh ht e
    have hs' := hb.project hB' hh (Iic e)
    have hn' : e < l+a+n*a := by push_cast at hn; linarith
    have hind := ih hL hs' hB' hn'
    let W := inWindow H T k (Ioo f M)
    have hud : W ≤ levels H (Iic M) :=
      inf_le_left.trans (levels_mono H (I:=Ioo f M) (fun _ hi => hi.2.le))
    have hh' := (hb.project hB' hh (Iic e)ᶜ).rank W hud (hw.high hh ht hf hu)
    have hv' := score_project hh (Iic e) hy w
    simp only [Fintype.card_unit,Nat.cast_one,one_mul] at hc hx
    have hnw : 0 ≤ (countAt H T k (Ioo f M):ℝ)*B := by positivity
    apply d.step (X':=score Y (fun i => proj hh (Iic e) (w i)))
      (Y':=powerSum (fun i => proj hh (Iic e) (w i))) (powerSum_nonneg _) hnw
    · have hw' : powerSum (fun i => proj hh (Iic e)ᶜ (w i)) ≤
          R*((countAt H T k (Ioo f M):ℝ)*B) := hh'.trans_eq (by
        unfold countAt W; ring)
      exact hx.trans (add_le_add
        (hv'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw' zero_le_two))) le_rfl)
    · exact (powerSum_project hh _ _).trans hc
    · exact hind.trans_eq (by unfold w; ring)

lemma free_layers [Nonempty κ] (hh : IsSelfAdjoint H) (ht : ∀ z, Commute (T z) H)
    (hy : ‖Y‖ ≤ 1) (d : Budget R rate err D)
    (hp : Layer H Y T 0 P a b M R rate err) (he : e ≤ M) (hf : f ≤ e) (hu : e+b < M)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (q : ℕ → AddChar G ℂ) {m : ℕ}
    (hq : ∀ i < m, ∃ A : κ → Op E, Layer H Y T (q i) A a b M R rate err)
    (hv : Restricted H T v k 0 u) (hs : Bessel H M v B) (hB : 0 ≤ B)
    (hm : u + m*b ≤ e) {n : ℕ} (hn : e < n*a) :
    score Y v ≤ D^(n+m) * (err*powerSum v +
      (countAt H T (k+∑ i ∈ Finset.range m, q i) (Ioo f M):ℝ)*B / (Fintype.card κ:ℝ)^m) := by
  induction m generalizing ι v k u B with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hm
    simp only [Finset.range_zero,Finset.sum_empty,add_zero,pow_zero,div_one]
    exact padding hh ht hy d hp he hf hu (hv.incl le_rfl hm) hs hB (by simpa using hn)
  | succ m ih =>
    obtain ⟨A,hA⟩ := hq m (by omega)
    push_cast at hm
    have hr := d.cost
    have hc : u ≤ M := le_trans (le_trans (le_add_of_nonneg_right (by positivity)) hm) he
    obtain ⟨hw,hz,hx⟩ := hA.estimates hv hc hs hB
    have hq' := fun i (hi : i < m) => hq i (Nat.lt_succ_of_lt hi)
    have hv' := (hA.restrict hv).incl (show (0:ℝ) ≤ 0+a by linarith) le_rfl
    have hi := ih hq' hv' hw (mul_nonneg hr hB) (by linarith)
    let Z := (countAt H T (k+∑ i ∈ Finset.range (m+1), q i) (Ioo f M):ℝ)*B / (Fintype.card κ:ℝ)^m
    let c : ℝ := Fintype.card κ
    have hc' : 0 < c := by unfold c; positivity
    have hZ : 0 ≤ Z := by unfold Z; positivity
    have hvw := powerSum_nonneg v
    have hg : c*score Y v ≤ D^((n+m)+1)*(err*(c*powerSum v)+Z) := by
      apply d.step (X':=score Y (extend A v)) (Y':=powerSum (extend A v)) (by positivity) hZ
      · have hnn : 0 ≤ score Y (extend A v) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [mul_left_comm rate c,mul_left_comm err c]
        exact hx.trans (add_le_add (by linarith [mul_nonneg hr hZ]) le_rfl)
      · rw [mul_left_comm R c]; exact hz
      · refine hi.trans_eq ?_
        unfold Z
        rw [show k + ∑ i ∈ Finset.range (m+1), q i = k + q m + ∑ i ∈ Finset.range m, q i by
          rw [Finset.sum_range_succ]; abel]
        ring
    apply le_of_mul_le_mul_left _ hc'
    refine hg.trans_eq ?_
    rw [← Nat.add_assoc, pow_succ (Fintype.card κ:ℝ)]
    unfold Z c
    field_simp

end Holsm
