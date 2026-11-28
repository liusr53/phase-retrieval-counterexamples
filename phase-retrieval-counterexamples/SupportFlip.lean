import Counterexamples

namespace Periodic
open Lean.Grind
variable {K : Type} [Field K]

/-- Put a free six-entry row on 1 + 4 Z/24 and three named coefficients on 4 Z/24. -/
def embed (a b c : K) (w : Row K) (backward : Bool) (i : Site) : K :=
  if i.val % 4 = 1 then w ⟨(i.val/4)%6,Nat.mod_lt _ (by decide)⟩
  else if i.val = 0 then a else if i.val = 12 then c
  else if i.val = (if backward then 20 else 4) then b else 0

/-- Multiplication by a + b t + c t³ or by its reversal in K[t]/(t⁶-1). -/
def conv (a b c : K) (v : Row K) (backward : Bool) (i : Fin 6) :=
  a*v i + b*v (i+(if backward then 1 else 5)) + c*v (i+3)

theorem embed_carried (a b c : K) (w : Row K) (f : Bool) :
    carried (embed a b c w f) (if f then rival else source) := by
  intro i hi
  have hs : i.val%4 ≠ 1 ∧ i.val ≠ 0 ∧ i.val ≠ 12 ∧ i.val ≠ (if f then 20 else 4) := by
    revert hi; revert i; revert f; decide +kernel
  simp [embed,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2]

def freeRow (x : Signal K) : Row K := fun j => x ⟨4*j.val+1,by omega⟩

theorem coordinates (x : Signal K) (hx : carried x source) :
    x = embed (x 0) (x 4) (x 12) (freeRow x) false := by
  funext i
  revert i
  apply every24
  all_goals first | rfl | (apply hx; decide +kernel)

private def lookup (v : Row K) (i : Fin 6) : K :=
  if i = 0 then v 0 else if i = 1 then v 1 else if i = 2 then v 2
  else if i = 3 then v 3 else if i = 4 then v 4 else v 5

/- Reversing just the common factor preserves the autocorrelation at every physical lag. -/
set_option maxHeartbeats 3000000 in
theorem factor_flip (a b c : K) (v : Row K) : ∀ k,
    corr (embed a b c (conv a b c v false) false) k =
    corr (embed a b c (conv a b c v true) true) k := by
  have tab : v = lookup v := by
    funext i
    revert i
    apply every6 <;> rfl
  rw [tab]
  apply every24
  all_goals
    simp only [corr,sum24,embed,conv]
    simp (config := {decide := true}) only [lookup,ite_true,ite_false,Semiring.mul_zero,
      Semiring.zero_mul,AddCommMonoid.zero_add,AddCommMonoid.add_zero] <;> grind only

def plusD (a b c : K) := (a+c)*(a+c)*(a+c)+b*b*b
def minusD (a b c : K) := (a-c)*(a-c)*(a-c)-b*b*b
def denom (a b c : K) := 2*plusD a b c*minusD a b c

/-- The sign is +1 or -1. Projection uses T³, where T is the one-step cyclic shift. -/
def chunk (a b c s : K) (w : Row K) (i : Fin 6) :=
  let d := a+s*c
  let p := fun j : Fin 6 => w j + s*w (j+3)
  d*d*p i - d*b*p (i+5) + b*b*p (i+4)

def numerator (a b c : K) (w : Row K) (i : Fin 6) :=
  minusD a b c * chunk a b c 1 w i + plusD a b c * chunk a b c (-1) w i

theorem right_inverse_scaled (a b c : K) (w : Row K) : ∀ i,
    conv a b c (numerator a b c w) false i = denom a b c * w i := by
  apply every6
  all_goals
    simp only [conv,numerator,chunk,denom,minusD,plusD]
    grind only

theorem row_surjective (a b c : K) (regular : denom a b c ≠ 0) (w : Row K) :
    ∃ v, conv a b c v false = w := by
  let d := denom a b c
  refine ⟨fun i => d⁻¹ * numerator a b c w i, ?_⟩
  funext i
  have eqn := right_inverse_scaled a b c w i
  have inv : d⁻¹*d=1 := Field.inv_mul_cancel regular
  change conv a b c (numerator a b c w) false i = d * w i at eqn
  unfold conv at eqn ⊢
  grind only

/-- Every source signal in the displayed principal open set has a rival on the other support. -/
theorem unknown_failure (x : Signal K) (hx : carried x source)
    (regular : denom (x 0) (x 4) (x 12) ≠ 0) :
    ∃ y : Signal K, carried y rival ∧ ∀ k, corr x k = corr y k := by
  let a := x 0
  let b := x 4
  let c := x 12
  obtain ⟨v,hv⟩ := row_surjective a b c regular (freeRow x)
  refine ⟨embed a b c (conv a b c v true) true,embed_carried _ _ _ _ true,?_⟩
  have eqn : x = embed a b c (conv a b c v false) false := by
    rw [hv]; exact coordinates x hx
  intro k
  exact (congrArg (fun z => corr z k) eqn).trans (factor_flip a b c v k)

end Periodic
