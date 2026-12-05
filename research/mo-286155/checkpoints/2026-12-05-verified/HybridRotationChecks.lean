import ObtuseRotationEscape

namespace OMA.S_mo_286155.ObtuseRotationChecks

open MirrorSlopeArithmetic ParametricApexChart
open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex
open ObtuseApexChart (Wall)

def hybridSpan : NearSpan :=
  ⟨nearSpan.low,.lit sourceX⟩

/-- The four corners coincide for the fixed source. Check each sign once. -/
def sourcePositive (range : Range) (a : Aff) : Bool :=
  (a.atCorner sourceX sourceY).positive range

private theorem sourcePositive_eq (range : Range) :
    sourcePositive range = fun a => a.positive range sourceBox := by
  funext a
  simp [sourcePositive,Aff.positive,sourceBox,MirrorAffineBounds.Box.corners]

def hybridCheck (range : Range) (pairs : ℕ) (nearFirst : Bool) : Bool :=
  let ox := Aff.lit (.lit sourceX)
  let oy := Aff.lit (.lit sourceY)
  let old := Aff.lit (.lit 0)
  (launchX pairs).nonzero range &&
    if nearFirst then checkTraceInitialNear hybridSpan range (sourcePositive range) 2 pairs ox oy old
    else checkTrace hybridSpan range (sourcePositive range) 2 pairs ox oy old

theorem fan_of_hybrid_check {ms : Fin 4 → Mirror} {k q K : ℝ}
    {range : Range} {pairs : ℕ} {nearFirst : Bool}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (right : (3/50:ℝ)<q*(1/2))
    (qUpper : q≤2) (wide : 1≤k*q)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (tilt : range.holds (-k)) (tested : hybridCheck range pairs nearFirst=true) :
    EscapeFan ms (3/50,1/2) := by
  obtain ⟨axisOk,trace⟩ := (Bool.and_eq_true _ _).mp tested
  have ready : (if nearFirst then
      checkWithInitialNear hybridSpan range sourceBox 2 pairs
        (Aff.lit (.lit sourceX)) (Aff.lit (.lit sourceY)) (Aff.lit (.lit 0))
    else checkWith hybridSpan range sourceBox 2 pairs
      (Aff.lit (.lit sourceX)) (Aff.lit (.lit sourceY)) (Aff.lit (.lit 0)))=true := by
    simpa only [sourcePositive_eq,checkWithInitialNear,checkWith] using trace
  have axis : (aim pairs).1.eval (-k)-(3/50:ℝ)≠0 := by
    simpa only [launchX,Expr.eval_sub,Expr.eval,sourceX,Rat.cast_div,Rat.cast_ofNat]
      using Expr.nonzero_real tilt axisOk
  have left : (-k)*(1/2:ℝ)<3/50 := by nlinarith only [kPos]
  have loVal : hybridSpan.low.eval (-k)=(3/50:ℝ)-k/2 := by
    norm_num [hybridSpan,nearSpan,sourceX,Expr.eval]
    ring
  have low : (3/50:ℝ)+(1-1/2)*(-k)≤hybridSpan.low.eval (-k) := by
    rw [loVal]
    ring_nf
    exact le_rfl
  have high : hybridSpan.high.eval (-k)≤(3/50:ℝ) := by
    norm_num [hybridSpan,sourceX,Expr.eval]
  cases nearFirst with
  | false =>
    exact fan_of_apex_check (box := sourceBox) (qmax := (2:ℚ))
      (ox := Aff.lit (.lit sourceX)) (oy := Aff.lit (.lit sourceY)) geo kPos (by norm_num) (by norm_num) left right
      (by norm_num; exact qUpper) wide low high apex disjoint tilt
      (by norm_num [sourceBox,sourceX,sourceY,MirrorAffineBounds.Box.contains])
      (by norm_num [sourceX,sourceY,Expr.eval]) axis (by simpa only [Bool.false_eq_true,if_false] using ready)
  | true =>
    let f : Chart := ⟨Aff.lit (.lit sourceX),Aff.lit (.lit sourceY),reflectTarget .near (aim pairs)⟩
    have source : f.origin (-k) (3/50) (1/2)=(3/50,1/2) := by
      norm_num [f,Chart.origin,sourceX,sourceY,Expr.eval]
    have moves : (f.direction (-k) (3/50) (1/2)).1≠0 := by
      simpa only [f,Chart.direction,Chart.origin,reflectTarget,Aff.value_lit,sourceX,Expr.eval,
        Rat.cast_div,Rat.cast_ofNat] using axis
    apply fan_of_chart_route geo kPos (by norm_num) (by norm_num) left right wide low high apex
      disjoint source moves
    intro region inside _ qStrict below
    have within : sourceBox.contains (3/50) (1/2) := by
      norm_num [sourceBox,sourceX,sourceY,MirrorAffineBounds.Box.contains]
    have startZero : (Aff.lit (.lit 0)).value (-k) (3/50) (1/2)=0 := by norm_num [Expr.eval]
    exact startZero ▸ apexRoute_of_checkWithInitialNear (qmax := (2:ℚ)) region tilt within
      (by norm_num; exact qUpper) (by rw [startZero])
      (by simpa using ready)
      (startZero.symm ▸ inside) (startZero.symm ▸ qStrict) (startZero.symm ▸ below)

/-- Each tilt in the covered range has an itinerary starting at one of
    the two mirrors and ending in a rightward departure from the apex. -/
inductive HybridCover : ℚ → ℚ → Prop
  | strip {lo hi : ℚ} {pairs : ℕ} {nearFirst : Bool}
      (checked : hybridCheck ⟨-hi,-lo⟩ pairs nearFirst=true) : HybridCover lo hi
  | join {lo mid hi : ℚ} : HybridCover lo mid → HybridCover mid hi → HybridCover lo hi

theorem HybridCover.checked {lo hi : ℚ} {k : ℝ} (cover : HybridCover lo hi)
    (lower : (lo:ℝ)≤k) (upper : k≤hi) :
    ∃ range pairs nearFirst, range.holds (-k) ∧ hybridCheck range pairs nearFirst=true := by
  induction cover with
  | @strip a b pairs nearFirst proof =>
    refine ⟨⟨-b,-a⟩,pairs,nearFirst,?_,proof⟩
    simpa [Range.holds] using (And.intro (neg_le_neg upper) (neg_le_neg lower))
  | @join a mid b _ _ left right =>
    rcases le_total k (mid:ℝ) with h | h
    · exact left lower h
    · exact right h upper

#print axioms fan_of_hybrid_check

end OMA.S_mo_286155.ObtuseRotationChecks
