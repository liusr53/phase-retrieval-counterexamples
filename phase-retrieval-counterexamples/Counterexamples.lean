import Std

namespace Periodic
open Lean.Grind
abbrev Site := Fin 24
abbrev Signal (K : Type) := Site → K
abbrev Row (K : Type) := Fin 6 → K

variable {K : Type} [Field K]

/-- Periodic real-amplitude autocorrelation, with a sum over all 24 positions. -/
def sum24 (f : Site → K) : K :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23
def corr (x : Signal K) (k : Site) : K := sum24 (fun i => x i * x (i+k))

def known : List Nat := [0,1,3,8,9,11,16,17,19]
def source : List Nat := [0,1,4,5,9,12,13,17,21]
def rival : List Nat := [0,1,5,9,12,13,17,20,21]

def folded (i j : Nat) := min ((24+i-j)%24) ((24+j-i)%24)
def distances (s : List Nat) :=
  ((List.range 13).filter fun d => s.any fun i => s.any fun j => folded i j == d)
def imageSite (k : Nat) (flip : Bool) (i : Nat) :=
  (k + (if flip then 24-i else i))%24

theorem sizes : known.length = 9 ∧ source.length = 9 ∧ rival.length = 9 ∧
    known.Nodup ∧ source.Nodup ∧ rival.Nodup ∧
    (distances known).length = 11 ∧ (distances source).length = 10 ∧
    distances source = distances rival := by decide +kernel

theorem distinct_shapes : ∀ k : Site, ∀ f : Bool,
    ¬ (source.all fun i => rival.contains (imageSite k.val f i)) = true := by decide +kernel

/-- Exhaustion is confined to residues; coefficient variables always stay symbolic. -/
theorem every24 {P : Site → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) : ∀ i, P i := by
  intro i
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 := by revert i; decide +kernel
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem every6 {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i, P i := by
  intro i
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def carried (x : Signal K) (s : List Nat) := ∀ i, i.val ∉ s → x i = 0

/-- Three times the block reflection on triples spaced eight sites apart. -/
def mix (x : Signal K) (i : Site) := -x i + 2*x (i+8) + 2*x (i+16)
def scale (h : K) (x : Signal K) (i : Site) := h*x i

theorem mix_carried (x : Signal K) (hx : carried x known) : carried (mix x) known := by
  intro i hi
  have h8 : (i+(8:Site)).val ∉ known := by
    revert hi; revert i; decide +kernel
  have h16 : (i+(16:Site)).val ∉ known := by
    revert hi; revert i; decide +kernel
  unfold mix
  rw [hx _ hi, hx _ h8, hx _ h16]
  grind

theorem scale_corr (h : K) (x : Signal K) (k : Site) :
    corr (scale h x) k = h*h*corr x k := by
  unfold corr sum24 scale
  grind only

/- The numerator of the reflection multiplies every autocorrelation by nine. -/
set_option maxHeartbeats 3000000 in
theorem mix_corr (x : Signal K) : ∀ k, corr (mix x) k = 9*corr x k := by
  apply every24 <;> simp only [corr,sum24,mix] <;> grind only

/-- All real intrinsic symmetries send the zeroth component to a signed input component. -/
def coordinateSeparated (x : Signal K) :=
  ∀ i, mix x 0 ≠ 3*x i ∧ mix x 0 ≠ -(3*x i)
def signedPermutation (x y : Signal K) : Prop :=
  ∃ p : Site → Site, (∀ i, y i = x (p i)) ∨ (∀ i, y i = -x (p i))

theorem fixed_failure (x : Signal K) (hx : carried x known)
    (openCondition : coordinateSeparated x) (h : K) (third : 3*h=1) :
    ∃ y : Signal K, carried y known ∧ (∀ k, corr y k = corr x k) ∧ ¬ signedPermutation x y := by
  refine ⟨scale h (mix x), ?_, ?_, ?_⟩
  · intro i hi
    have e := mix_carried x hx i hi
    unfold scale
    grind only
  · intro k
    rw [scale_corr,mix_corr]
    grind only
  · rintro ⟨p,hp|hp⟩
    · have v := hp 0
      have ne := (openCondition (p 0)).1
      unfold scale at v
      grind only
    · have v := hp 0
      have ne := (openCondition (p 0)).2
      unfold scale at v
      grind only

end Periodic
