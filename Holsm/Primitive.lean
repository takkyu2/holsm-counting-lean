module

public import Holsm.Angles

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {d : G → Plane} {J K L R : ℝ} {p : AddChar G ℂ} {x : Plane} {f : G → ℝ}

lemma Grid.chain (h : Grid d J) (hs : J/breadth d ≤ 1) (hp : matchesAt d p x) :
    ∃ l : List (AddChar G ℂ), l.sum = p ∧
      ∀ q ∈ l, ∃ u, matchesAt d q u ∧ ‖u‖ ≤ 3*(J/breadth d) := by
  let δ := J/breadth d
  have hd : 0 < δ := div_pos h.jpos (breadth_pos d)
  have aux (v : Plane) (hv : ‖v‖ ≤ δ) (n : ℕ) (p : AddChar G ℂ) (x : Plane)
      (hx : matchesAt d p x) (he : ‖x-n • v‖ ≤ δ) :
      ∃ l : List (AddChar G ℂ), l.sum = p ∧
      ∀ q ∈ l, ∃ u, matchesAt d q u ∧ ‖u‖ ≤ 3*δ := by
    induction n generalizing p x with
    | zero =>
      rw [zero_smul,sub_zero] at he
      refine ⟨[p],by simp,?_⟩
      intro q hq
      rw [List.mem_singleton.mp hq]
      exact ⟨x,hx,by linarith⟩
    | succ n ih =>
      obtain ⟨q,u,hq,hu⟩ := h.point (n • v) hs
      obtain ⟨l,hl,hh⟩ := ih q u hq hu
      refine ⟨(p-q)::l,by simp [hl],?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · refine ⟨x-u,hx.sub hq,?_⟩
        rw [show x-u = (x-(n+1) • v) - (u-n • v) + v by rw [succ_nsmul]; abel]
        have ht' : ‖u-n • v‖ ≤ δ := hu
        exact (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans (by linarith))
      · exact hh t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (‖x‖/δ)
  have hn' : 0 < (n:ℝ) := (div_nonneg (norm_nonneg _) hd.le).trans_lt hn
  let v := (n:ℝ)⁻¹ • x
  have hv : ‖v‖ ≤ δ := by
    rw [show v = (n:ℝ)⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hn']
    exact ((div_lt_iff₀ hd).mp hn).le
  have he : n • v = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ hn'.ne' _
  exact aux v hv n p x hp (by rw [he,sub_self,norm_zero]; exact hd.le)

def neighborhood (d : G → Plane) (J : ℝ) (i : G) := patch d i J

lemma Grid.winding (h : Grid d J) (hp : matchesAt d p x)
    (hL : 0 < L) (hs : ‖x‖ ≤ 1/32) (hr : L*‖x‖ ≤ R) (hk : 2*R*J ≤ K) :
    ∃ s, Winding (neighborhood d J) L K p s := by
  obtain ⟨f,hf⟩ := hp.turnLift
  refine ⟨fun i => L*f i,?_,?_,?_,?_,?_⟩
  · intro i
    exact ⟨mul_nonneg hL.le (hf.unit i).1,mul_lt_of_lt_one_right hL (hf.unit i).2⟩
  · intro i
    rw [mul_div_cancel_left₀ _ hL.ne']
    exact hf.value i
  · intro z i
    rcases hf.wrap z i with he|he
    · left; rw [he]; ring
    · right; rw [he]; ring
  · intro i j hj
    have ht := hf.near hp hL hr (patch_iff.mp hj)
    unfold Near at *
    rcases ht with ht|ht|ht
    · exact .inl (ht.trans hk)
    · exact .inr (.inl (ht.trans hk))
    · exact .inr (.inr (ht.trans hk))
  · intro i
    obtain ⟨w,hw,hw',hx⟩ := hf.words h hp hs i
    refine ⟨w,hw,hw',fun j hj => ?_⟩
    exact (mul_le_mul_of_nonneg_left (hx j hj) hL.le).trans_eq (by ring)

lemma Grid.regular (h : Grid d J) (hc : side G/J ≤ breadth d)
    (hl : 96*J^2 ≤ side G) (hk : 6*J^3 ≤ K) :
    RegularTorus (neighborhood d J) (side G) K := by
  have hj := h.jpos
  have hp := side_pos G
  have hd := breadth_pos d
  have ht : side G*(J/breadth d) ≤ J^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hj).mp hc) hj.le]
  have hs : 3*(J/breadth d) ≤ 1/32 := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  refine ⟨(side_sq G).symm,?_⟩
  intro p
  obtain ⟨x,hp',_⟩ := h.zone p
  obtain ⟨l,hl',hw⟩ := h.chain (by linarith) hp'
  refine ⟨l,hl',?_⟩
  intro q hq
  obtain ⟨u,hu,hu'⟩ := hw q hq
  exact h.winding (R:=3*J^2) hu hp (hu'.trans hs)
    (by linarith [mul_le_mul_of_nonneg_left hu' hp.le]) (by linarith)

end Holsm
