module

public import Holsm.Breadth

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l : G → Site} {u v : Site} {x y : G} {R : ℝ}

omit [Fintype G] in
lemma NoWrap.mono {r : ℝ} (h : NoWrap q R) (hr : r ≤ R) : NoWrap q r :=
  fun u hu hh => hr.trans (h u hu hh)

lemma Shortest.width (s : Shortest q l) (hn : NoWrap q R) (hR : 8 ≤ R) :
    R/40 ≤ breadth (disp l) ∧ R/8 ≤ side G := by
  let n := ⌊R/4⌋₊
  have ht : (n:ℝ) ≤ R/4 := Nat.floor_le (by linarith)
  have hl : R/8 ≤ (n:ℝ) := by
    change R/8 ≤ (⌊R/4⌋₊:ℝ)
    linarith [Nat.lt_floor_add_one (R/4)]
  obtain ⟨ha,hb⟩ := s.wide (n:=n) (by linarith) (hn.mono (by linarith))
  constructor <;> linarith

theorem growing.sizes {A : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
    {p : ∀ i, Site →+ A i} {z : ∀ i, A i → Site} (h : growing p)
    (s : ∀ i, Shortest (p i) (z i)) :
    Tendsto (fun i => side (A i)) atTop atTop ∧
    Tendsto (fun i => breadth (disp (z i))) atTop atTop := by
  have hh (B : ℝ) : ∀ᶠ i in atTop, B ≤ side (A i) ∧ B ≤ breadth (disp (z i)) := by
    filter_upwards [h (max 8 (40*B))] with i hi
    have hm : 8 ≤ max 8 (40*B) := le_max_left ..
    obtain ⟨a,b⟩ := (s i).width hi hm
    constructor <;> linarith [le_max_right 8 (40*B)]
  exact ⟨tendsto_atTop.2 fun B => (hh B).mono fun _ x => x.1,
    tendsto_atTop.2 fun B => (hh B).mono fun _ x => x.2⟩

end Holsm
