import OMAStatements.S_mo_286155
import Mathlib.Tactic.Push

namespace OMA.R_mo_286155_R1

open OMA.S_mo_286155

/-!
The first-hit rules give a direct escape for up to two mirrors.
Aim along one supporting line and the other segment can intercept
at most one of the two orientations. For the remaining cases
only sources for which every nonzero launch hits a mirror on
its first flight need to be considered.
-/

private theorem tangent_nonzero (m : Mirror) : m.tangent ≠ (0, 0) := by
  intro eq
  have hx : m.endPoint.1 - m.startPoint.1 = 0 := congrArg Prod.fst eq
  have hy : m.endPoint.2 - m.startPoint.2 = 0 := congrArg Prod.snd eq
  exact m.nondegenerate (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)

private theorem opposite_nonzero {v : Point} (hv : v ≠ (0, 0)) :
    (-v.1,-v.2) ≠ (0, 0) := by
  intro eq
  have hx : -v.1 = 0 := congrArg Prod.fst eq
  have hy : -v.2 = 0 := congrArg Prod.snd eq
  exact hv (Prod.ext (neg_eq_zero.mp hx) (neg_eq_zero.mp hy))

/-- A transverse hit fixes a single signed parameter along the entire line
through the source, including points behind it. -/
private theorem line_equation {source v : Point} {t : ℝ} {m : Mirror}
    (hit : Hit ⟨source, v⟩ m t) :
    t * (v.1*m.tangent.2 - v.2*m.tangent.1) =
      (m.startPoint.1-source.1)*m.tangent.2 -
      (m.startPoint.2-source.2)*m.tangent.1 := by
  obtain ⟨s, _, _, h⟩ := hit.2.1
  have hx : source.1+t*v.1 = m.startPoint.1+s*m.tangent.1 := congrArg Prod.fst h
  have hy : source.2+t*v.2 = m.startPoint.2+s*m.tangent.2 := congrArg Prod.snd h
  calc
    _ = ((source.1+t*v.1)*m.tangent.2 - (source.2+t*v.2)*m.tangent.1) -
        (source.1*m.tangent.2 - source.2*m.tangent.1) := by grind
    _ = _ := by rw [hx, hy]; grind

/-- A single mirror cannot meet both opposite rays transversely. -/
private theorem one_side (m : Mirror) (source v : Point) :
    (∀ t, ¬ Hit ⟨source, v⟩ m t) ∨
    (∀ t, ¬ Hit ⟨source, (-v.1,-v.2)⟩ m t) := by
  classical
  by_cases forward : ∃ t, Hit ⟨source, v⟩ m t
  · right
    obtain ⟨t, ht⟩ := forward
    intro u hu
    have h := (line_equation ht).trans (line_equation hu).symm
    dsimp at h
    have zero : (t+u) * (v.1*m.tangent.2 - v.2*m.tangent.1) = 0 := by grind
    have nz : t+u ≠ 0 := ne_of_gt (add_pos ht.1 hu.1)
    exact ht.2.2 (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz))
  · exact .inl (fun t h => forward ⟨t, h⟩)

private theorem tangent_clear (m : Mirror) (source : Point) (t : ℝ) :
    ¬ Hit ⟨source, m.tangent⟩ m t :=
  fun h => h.2.2 (mul_comm _ _)

private theorem opposite_tangent_clear (m : Mirror) (source : Point) (t : ℝ) :
    ¬ Hit ⟨source, (-m.tangent.1,-m.tangent.2)⟩ m t := by
  intro h
  apply h.2.2
  change -(m.tangent.1)*m.tangent.2 = -(m.tangent.2)*m.tangent.1
  grind

/-- With at most two mirrors, a direct ray escapes without any bounce.
Choose a direction parallel to the first mirror. The second mirror cannot
block both orientations of that line. Neither disjointness nor a restriction
on the source is needed for this particular statement about transverse hits. -/
private theorem atMostTwo_direct {n : ℕ} (hn : n ≤ 2) (mirrors : Fin n → Mirror) (source : Point) :
    ∃ v : Point, v ≠ (0, 0) ∧ ∀ i t, ¬ Hit ⟨source, v⟩ (mirrors i) t := by
  cases n with
  | zero => exact ⟨(1,0), fun h => one_ne_zero (congrArg Prod.fst h), fun i => Fin.elim0 i⟩
  | succ n =>
    cases n with
    | zero =>
      refine ⟨(mirrors 0).tangent, tangent_nonzero _, ?_⟩
      intro i
      have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
      rw [hi]
      exact tangent_clear _ _
    | succ k =>
      have hk : k = 0 := by omega
      subst k
      have both {v : Point} (h₀ : ∀ t, ¬ Hit ⟨source, v⟩ (mirrors 0) t)
          (h₁ : ∀ t, ¬ Hit ⟨source, v⟩ (mirrors 1) t) :
          ∀ i t, ¬ Hit ⟨source, v⟩ (mirrors i) t := by
        intro i
        have hi : i = 0 ∨ i = 1 := by
          by_cases h : i.val = 0
          · exact .inl (Fin.ext h)
          · exact .inr (Fin.ext (by change i.val = 1; omega))
        rcases hi with rfl | rfl
        · exact h₀
        · exact h₁
      rcases one_side (mirrors 1) source (mirrors 0).tangent with clear | clear
      · exact ⟨_, tangent_nonzero _, both (tangent_clear _ _) clear⟩
      · exact ⟨_, opposite_nonzero (tangent_nonzero _),
          both (opposite_tangent_clear _ _) clear⟩

private theorem atMostTwo_escape {n : ℕ} (hn : n ≤ 2) (mirrors : Fin n → Mirror) (source : Point) :
    ∃ v : Point, v ≠ (0, 0) ∧ Escapes mirrors ⟨source, v⟩ := by
  obtain ⟨v, move, clear⟩ := atMostTwo_direct hn mirrors source
  exact ⟨v, move, .free _ move clear⟩

/-- Three mirrors whose segments intercept every direct launch. -/
def H1 : Prop :=
  ∀ (mirrors : Fin 3 → Mirror) (source : Point),
    (∀ i j, i ≠ j → Disjoint (mirrors i).closedSegment (mirrors j).closedSegment) →
    (∀ i, source ∉ (mirrors i).closedSegment) →
    (∀ d : Point, d ≠ (0,0) → ∃ i t, Hit ⟨source,d⟩ (mirrors i) t) →
    ∃ d : Point, d ≠ (0,0) ∧ Escapes mirrors ⟨source,d⟩

/-- Four mirrors with a parallel pair of supporting directions. -/
def H2 : Prop :=
  ∀ (mirrors : Fin 4 → Mirror) (source : Point),
    (∀ i j, i ≠ j → Disjoint (mirrors i).closedSegment (mirrors j).closedSegment) →
    (∀ i, source ∉ (mirrors i).closedSegment) →
    (∃ i j, i ≠ j ∧ (mirrors i).tangent.1 * (mirrors j).tangent.2 =
      (mirrors i).tangent.2 * (mirrors j).tangent.1) →
    (∀ d : Point, d ≠ (0,0) → ∃ i t, Hit ⟨source,d⟩ (mirrors i) t) →
    ∃ d : Point, d ≠ (0,0) ∧ Escapes mirrors ⟨source,d⟩

/-- Four mirrors with pairwise nonparallel supporting directions. -/
def H3 : Prop :=
  ∀ (mirrors : Fin 4 → Mirror) (source : Point),
    (∀ i j, i ≠ j → Disjoint (mirrors i).closedSegment (mirrors j).closedSegment) →
    (∀ i, source ∉ (mirrors i).closedSegment) →
    (∀ i j, i ≠ j → (mirrors i).tangent.1 * (mirrors j).tangent.2 ≠
      (mirrors i).tangent.2 * (mirrors j).tangent.1) →
    (∀ d : Point, d ≠ (0,0) → ∃ i t, Hit ⟨source,d⟩ (mirrors i) t) →
    ∃ d : Point, d ≠ (0,0) ∧ Escapes mirrors ⟨source,d⟩

/-- Five or more mirrors whose segments intercept every direct launch. -/
def H4 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (mirrors : Fin n → Mirror) (source : Point),
    (∀ i j, i ≠ j → Disjoint (mirrors i).closedSegment (mirrors j).closedSegment) →
    (∀ i, source ∉ (mirrors i).closedSegment) →
    (∀ d : Point, d ≠ (0,0) → ∃ i t, Hit ⟨source,d⟩ (mirrors i) t) →
    ∃ d : Point, d ≠ (0,0) ∧ Escapes mirrors ⟨source,d⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_286155.main := by
  intro three parallel skew many n mirrors source disjoint outside
  classical
  by_cases firstFlight :
      ∀ d : Point, d ≠ (0,0) → ∃ i t, Hit ⟨source,d⟩ (mirrors i) t
  · by_cases small : n ≤ 2
    · exact atMostTwo_escape small mirrors source
    by_cases exactlyThree : n = 3
    · subst n
      exact three mirrors source disjoint outside firstFlight
    by_cases exactlyFour : n = 4
    · subst n
      by_cases pair :
          ∃ i j, i ≠ j ∧ (mirrors i).tangent.1 * (mirrors j).tangent.2 =
            (mirrors i).tangent.2 * (mirrors j).tangent.1
      · exact parallel mirrors source disjoint outside pair firstFlight
      · refine skew mirrors source disjoint outside (fun i j ne eq => pair ⟨i,j,ne,eq⟩) firstFlight
    exact many n (by omega) mirrors source disjoint outside firstFlight
  · push Not at firstFlight
    obtain ⟨d,moving,clear⟩ := firstFlight
    exact ⟨d,moving,.free _ moving clear⟩

end OMA.R_mo_286155_R1
