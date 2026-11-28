import Generic
import SupportFlip

namespace Periodic
open Lean.Grind
open Test (constant coord add mul)
variable {K : Type} [Field K]

private def subT (p q : Test K) := add p (mul (constant (-1)) q)
private def cubeT (p : Test K) := mul (mul p p) p
private def tripleT (i : Site) : Test K := mul (constant 3) (coord i)
private def mixedT : Test K :=
  subT (add (mul (constant 2) (coord 8)) (mul (constant 2) (coord 16))) (coord 0)
private def separateT (i : Site) : Test K :=
  mul (subT mixedT (tripleT i)) (add mixedT (tripleT i))

private theorem separate_iff (x : Signal K) (i : Site) :
    (separateT i).value x ≠ 0 ↔ mix x 0 ≠ 3*x i ∧ mix x 0 ≠ -(3*x i) := by
  change (2*x 8+2*x 16+(-1)*x 0+(-1)*(3*x i))*(2*x 8+2*x 16+(-1)*x 0+3*x i) ≠ 0 ↔
    -x 0+2*x 8+2*x 16 ≠ 3*x i ∧ -x 0+2*x 8+2*x 16 ≠ -(3*x i)
  constructor
  · intro h
    constructor <;> intro e <;> apply h <;> grind only
  · rintro ⟨h₁,h₂⟩ h
    rcases Field.of_mul_eq_zero h with h|h <;> grind only

private def productT (f : Site → Test K) : List Site → Test K
  | [] => constant 1
  | i::xs => mul (f i) (productT f xs)

private theorem product_iff (f : Site → Test K) (xs : List Site) (x : Signal K) :
    (productT f xs).value x ≠ 0 ↔ ∀ i ∈ xs, (f i).value x ≠ 0 := by
  induction xs with
  | nil => simp [productT,Test.value]; grind only
  | cons i is ih =>
    change (f i).value x * (productT f is).value x ≠ 0 ↔ _
    constructor
    · intro h
      have hi : (f i).value x ≠ 0 := by intro hz; rw [hz] at h; grind only
      have hs : (productT f is).value x ≠ 0 := by intro hz; rw [hz] at h; grind only
      simpa [List.mem_cons] using And.intro hi (ih.mp hs)
    · intro h hz
      rcases Field.of_mul_eq_zero hz with hi|hs
      · exact h i (by simp) hi
      · exact (ih.mpr (fun j hj => h j (List.mem_cons_of_mem i hj))) hs

private def fixedT : Test K := productT separateT (List.finRange 24)

private theorem fixed_iff (x : Signal K) :
    fixedT.value x ≠ 0 ↔ coordinateSeparated x := by
  unfold fixedT
  rw [product_iff]
  simp [coordinateSeparated,separate_iff,List.mem_finRange]

private def regularT : Test K :=
  let a := coord 0
  let b := coord 4
  let c := coord 12
  mul (mul (constant 2) (add (cubeT (add a c)) (cubeT b)))
    (subT (cubeT (subT a c)) (cubeT b))

private theorem regular_eq (x : Signal K) :
    regularT.value x = denom (x 0) (x 4) (x 12) := by
  simp only [regularT,cubeT,subT,Test.value,denom,plusD,minusD]; grind only

private def sample (i : Site) : K :=
  if i=8 then 2 else if i=16 then 4 else if i.val ∈ known then 1 else 0

private theorem sample_carried : carried (sample (K:=K)) known := by
  intro i hi
  have h8 : i ≠ 8 := by intro h; subst i; exact hi (by decide)
  have h16 : i ≠ 16 := by intro h; subst i; exact hi (by decide)
  simp [sample,h8,h16,hi]

private theorem sample_separated [IsCharP K 0] : coordinateSeparated (sample (K:=K)) := by
  apply every24
  all_goals
    simp (config := {decide := true}) only [sample,mix,ite_true,ite_false]
    grind only

/-- Every inhabited polynomial principal open of the fixed nine-dimensional space
    contains a signal with a nontrivially ambiguous companion in the same space. -/
theorem conjecture_4_11_fails [IsCharP K 0]
    (p : Test K) (x : Signal K) (hx : carried x known) (hp : p.value x ≠ 0) :
    ∃ z : Signal K, carried z known ∧ p.value z ≠ 0 ∧
      ∃ y : Signal K, carried y known ∧ (∀ k, corr y k = corr z k) ∧ ¬ signedPermutation z y := by
  obtain ⟨z,hz,hp',hs⟩ := opens_meet infinite_of_char_zero known p fixedT x sample hx sample_carried hp
    ((fixed_iff _).mpr sample_separated)
  have third : (3:K)⁻¹ * 3 = 1 := Field.inv_mul_cancel (by grind only)
  exact ⟨z,hz,hp',fixed_failure z hz ((fixed_iff _).mp hs) (3:K)⁻¹ (by grind only)⟩

/-- Every inhabited polynomial principal open of the source space meets the projection
    of the incidence relation for the two inequivalent nine-site patterns. -/
theorem conjecture_4_8_fails [IsCharP K 0]
    (p : Test K) (x : Signal K) (hx : carried x source) (hp : p.value x ≠ 0) :
    ∃ z : Signal K, carried z source ∧ p.value z ≠ 0 ∧
      ∃ y : Signal K, carried y rival ∧ ∀ k, corr z k = corr y k := by
  let w : Signal K := embed 4 1 2 (fun _ => 1) false
  have hw : regularT.value w ≠ 0 := by
    rw [regular_eq]
    change 2*((4+2)*(4+2)*(4+2)+1*1*1 : K)*((4-2)*(4-2)*(4-2)-1*1*1) ≠ 0
    grind only
  obtain ⟨z,hz,hp',hr⟩ := opens_meet infinite_of_char_zero source p regularT x w hx
    (embed_carried _ _ _ _ false) hp hw
  rw [regular_eq] at hr
  exact ⟨z,hz,hp',unknown_failure z hz hr⟩

end Periodic
