module

public import Holsm.Shortest

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l : G → Site} {u v : Site} {x y : G} {R : ℝ}

namespace Shortest

lemma upper (s : Shortest q l) (x : G) (hr : 0 ≤ R) :
    ((patch (disp l) x R).card:ℝ) ≤ (2*R+1)^2 := by
  refine le_trans ?_ (card_square hr).2
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun y => l (x-y))
  · intro y hy
    exact mem_square.mpr (patch_iff.mp hy)
  · intro y _ z _ he
    have hh := congrArg q he
    rw [s.section',s.section'] at hh
    exact sub_right_injective hh

/-- A single period already bounds the effective transverse length,
by packing translates of a shortest section in a square. -/
lemma period (s : Shortest q l) : NoWrap q (breadth (disp l)/25) := by
  classical
  intro u hq hu
  let D := 1+‖disp l‖
  let t := ‖xy u‖
  have ht : 0 < t := norm_pos_iff.mpr (by
    intro he
    exact hu (xy_injective (by rw [he,xy_zero])))
  have hd : 1 ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  have hd0 : 0 < D := by linarith
  let a := ⌊D/t⌋₊+1
  let f : G × Fin a → Site := fun z => l z.1+z.2.val • u
  have hf (x : G) (i : Fin a) : q (f (x,i)) = x := by
    simp only [f,map_add,map_nsmul,s.section',hq,smul_zero,add_zero]
  have hfi : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    have he := congrArg q h
    rw [hf,hf] at he
    subst y
    have hh : i.val • u = j.val • u := add_left_cancel h
    have he' := congrArg (fun z => ‖xy z‖) hh
    simp only [xy_nsmul,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at he'
    have hij := mul_right_cancel₀ ht.ne' he'
    rw [Fin.ext (Nat.cast_injective hij)]
  have hcard : Fintype.card (G × Fin a) ≤ (squareZ (2*D)).card := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn f _ hfi.injOn
    rintro ⟨x,i⟩ _
    apply mem_square.mpr
    change ‖xy (l x + i.val • u)‖ ≤ _
    rw [xy_add,xy_nsmul]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hi : (i.val:ℝ) ≤ D/t :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)).trans (Nat.floor_le (by positivity))
    have hl : ‖xy (l x)‖ ≤ D :=
      (norm_le_pi_norm (disp l) x).trans (le_add_of_nonneg_left zero_le_one)
    linarith only [hl,show (i.val:ℝ)*‖xy u‖ ≤ D from (le_div_iff₀ ht).mp hi]
  rw [Fintype.card_prod,Fintype.card_fin] at hcard
  have hv := vol_pos G
  have hh : vol G * (D/t) ≤ 25*D^2 := by
    calc
      _ ≤ vol G * a := by
        apply mul_le_mul_of_nonneg_left _ hv.le
        simpa only [a,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (D/t)).le
      _ ≤ ((squareZ (2*D)).card:ℝ) := by rw [vol,← Nat.cast_mul]; exact Nat.cast_le.mpr hcard
      _ ≤ (2*(2*D)+1)^2 := (card_square (by positivity)).2
      _ ≤ 25*D^2 := by nlinarith
  change vol G / D / 25 ≤ t
  rw [div_le_iff₀ (by norm_num),div_le_iff₀ hd0]
  apply le_of_mul_le_mul_right _ hd0
  rw [← mul_div_assoc,div_le_iff₀ ht] at hh
  linarith only [hh]

lemma small (s : Shortest q l) (x : G) (hr : 0 ≤ R)
    (hn : NoWrap q (2*R+1)) :
    R^2 ≤ ((patch (disp l) x R).card:ℝ) := by
  refine (card_square hr).1.trans (Nat.cast_le.mpr ?_)
  apply Finset.card_le_card_of_injOn (fun z => x-q z)
  · intro z hz
    apply patch_iff.mpr
    rw [sep,sub_sub_cancel]
    exact (s.short _).trans (mem_square.mp hz)
  · intro y hy z hz he
    exact hn.injective (sub_right_injective he) (by linarith [mem_square.mp hy,mem_square.mp hz])

lemma lower (s : Shortest q l) (x : G) (hr : 0 ≤ R) (he : R ≤ breadth (disp l)) :
    R^2/10000 ≤ ((patch (disp l) x R).card:ℝ) := by
  refine le_trans ?_ (b := ((patch (disp l) x (R/100)).card:ℝ))
    (Nat.cast_le.mpr (Finset.card_le_card ?_))
  · rw [show R^2/10000 = (R/100)^2 by ring]
    refine (card_square (by positivity)).1.trans (Nat.cast_le.mpr ?_)
    apply Finset.card_le_card_of_injOn (fun z => x-q z)
    · intro z hz
      apply patch_iff.mpr
      rw [sep,sub_sub_cancel]
      exact (s.short _).trans (mem_square.mp hz)
    · intro y hy z hz hh
      exact s.period.injective (sub_right_injective hh)
        (by linarith [mem_square.mp hy,mem_square.mp hz,breadth_pos (disp l)])
  · intro y hy
    exact patch_iff.mpr ((patch_iff.mp hy).trans (by linarith))

end Shortest

end Holsm
