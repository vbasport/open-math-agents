import ObtuseNearApexOutwardFan

namespace OMA.S_mo_286155.ObtuseNearApexEscape

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open MirrorInteriorLeg AdaptiveApex MirrorEndpointPerturbation ObtuseHorizontalFrequency
open ObtuseApexEscapeFan ReflectingCornerEscapeFan ObtuseDirectTipAim

/-- An offset from the unfolded apex aim can send a ray outward even
beyond the apex cutoff. The left mirror must extend below its next hit
or be missed, and the opposing mirror must start above the intervening crossing. -/
theorem open_fan_via_near_at_offset {ms : Fin 4 → Mirror} {k q H K x y d₀ : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (offset : 0<d₀)
    (outward : x-d₀≤ObtuseDirectApexRegion.sourceCutoff k q*(2*H-y))
    (aimRate : d₀<x-(-k)*(2*H-y))
    (opposingGap : (2*H-y)*d₀<min (ms 1).startPoint.2 (ms 1).endPoint.2*
      (d₀-(x-q*(2*H-y))))
    (inside : H*x/(2*H-y)+(H-y)/(2*H-y)*d₀<q*H)
    (near : (H*x/(2*H-y)+(H-y)/(2*H-y)*d₀,H)∈(ms 2).reflectingSegment) :
    EscapeFan ms (x,y) := by
  let V := 2*H-y
  let B := H-y
  let S := B/V
  let a := H*x/V
  let c₀ := a+S*d₀
  let P := x-(-k)*V
  let Q := q*V-x
  let L := min (ms 1).startPoint.2 (ms 1).endPoint.2
  have hPos := yPos.trans below
  have vAbove : y<V := by dsimp [V]; linarith only [below]
  have vPos := yPos.trans vAbove
  have bPos : 0<B := sub_pos.mpr below
  have sPos : 0<S := div_pos bPos vPos
  have sLt : S<1 := (div_lt_one vPos).mpr (by dsimp [B,V]; linarith only [hPos])
  have leftV : (-k)*V<x := (mul_lt_mul_of_neg_left vAbove (neg_neg_of_pos kPos)).trans left
  have rightV : 0<Q := sub_pos.mpr (right.trans (mul_lt_mul_of_pos_left vAbove qPos))
  have clock : S*V=B := div_mul_cancel₀ _ vPos.ne'
  have crop : V+S*(-V)=H := by dsimp [V,B] at *; linarith only [clock]
  have gap₀ : V*d₀<L*(d₀+Q) := by
    change V*d₀<L*(d₀-(x-q*V)) at opposingGap
    dsimp [Q]
    linarith only [opposingGap]
  have lPos : 0<L := by
    by_contra! opposite
    have bound := mul_nonpos_of_nonpos_of_nonneg opposite (add_nonneg offset.le rightV.le)
    linarith only [gap₀,bound,mul_pos vPos offset]
  let high := max (ms 2).startPoint.1 (ms 2).endPoint.1
  have cRight : c₀<q*H := inside
  have room := ObtuseNearEndpointJump.horizontal_reflecting_range geo.near near
  have cHigh : c₀<high := room.2
  let δ := min (P-d₀)
    (min ((L*(d₀+Q)-V*d₀)/V) (min ((q*H-c₀)/S) ((high-c₀)/S)))
  have δPos : 0<δ := lt_min (sub_pos.mpr aimRate)
    (lt_min (div_pos (sub_pos.mpr gap₀) vPos)
      (lt_min (div_pos (sub_pos.mpr cRight) sPos) (div_pos (sub_pos.mpr cHigh) sPos)))
  have center : x+S*(-x)=a := by
    change x+((H-y)/V)*(-x)=H*x/V
    field_simp [vPos.ne']
    dsimp [V]
    ring
  obtain ⟨aLeft,_⟩ := near_apex_aim_between_supports kPos qPos yPos below left right
  refine ⟨(c₀-x,B),(S,0),δ,δPos,?_,?_⟩
  · change (c₀-x)*0-B*S≠0
    exact (show (c₀-x)*0-B*S<0 by nlinarith only [mul_pos bPos sPos]).ne
  · intro e span
    let d := d₀+e
    let c := c₀+S*e
    let r : Ray := ⟨(x,y),(c-x,B)⟩
    let v := aimedAtAxis x V d
    let descend : Ray := ⟨advance v.origin v.direction S,v.direction⟩
    have dPositive : 0<d := add_pos offset span.1
    have roomBounds :
        e<P-d₀ ∧ e<(L*(d₀+Q)-V*d₀)/V ∧
          e<(q*H-c₀)/S ∧ e<(high-c₀)/S := by simpa only [δ,lt_min_iff] using span.2
    have dRate : 0<P-d := by dsimp [d]; linarith only [roomBounds.1]
    have gapOk : V*d<L*(d+Q) := by
      have extra := (lt_div_iff₀ vPos).mp roomBounds.2.1
      have more := mul_pos lPos span.1
      dsimp [d]
      nlinarith only [extra,more]
    have tiltClear : ∀ t, ¬ClosedContact v (ms 1) t := by
      apply right_clear_below_endpoint geo.right
      · change 0<q*V-x at rightV
        linarith only [dPositive,rightV]
      · change V*d<L*(d-(x-q*V))
        have same : d-(x-q*V)=d+Q := by dsimp [Q]; ring
        rwa [same]
    have capClear : ∀ t, ¬ClosedContact descend (ms 2) t := by
      intro t hit
      have level := level_at_closed_point geo.near hit.2.1
      change V+S*(-V)+t*(-V)=H at level
      linarith only [crop,level,mul_pos hit.1 vPos]
    have escapes := escape_cropped_axis_aim geo kPos qPos wide hPos vPos leftV
      sPos.le sLt (crop.le.trans geo.heights.le) dPositive dRate (by dsimp [d]; linarith only [outward,span.1]) tiltClear capClear
    have nearUp : c₀<c := lt_add_of_pos_right c₀ (mul_pos sPos span.1)
    have cLeft : (-k)*H<c := by
      have aToC : a<c₀ := lt_add_of_pos_right a (mul_pos sPos offset)
      exact aLeft.trans (aToC.trans nearUp)
    have cInside : c<q*H := by
      have extra := (lt_div_iff₀ sPos).mp roomBounds.2.2.1
      dsimp [c]
      nlinarith only [extra]
    have capHigh : c≤high := by
      have extra := (lt_div_iff₀ sPos).mp roomBounds.2.2.2
      dsimp [c]
      nlinarith only [extra]
    have present := (ObtuseCornerReduction.horizontal_closed geo.near c).mpr
      ⟨room.1.le.trans nearUp.le,capHigh⟩
    obtain ⟨first,reflects⟩ := near_contact_at geo below left right cLeft cInside present
    have aim : advance (c₀-x,B) (S,0) e=r.direction := by
      apply Prod.ext <;> dsimp [advance,r,c] <;> ring
    change EscapesWithReflectingTips ms ⟨r.origin,advance (c₀-x,B) (S,0) e⟩
    rw [aim]
    apply ObtuseDirectTipEscape.reflect_and_escape first
    have horizontal : x+S*(d-x)=c := by
      dsimp [d,c,c₀]
      nlinarith only [center]
    have state : afterHit r (ms 2) 1=rescale S descend := by
      rw [reflects]
      apply ray_eq
      · exact Prod.ext horizontal.symm crop.symm
      · apply Prod.ext
        · change c-x=S*(d-x)
          linarith only [horizontal]
        · change -B=S*(-V)
          linarith only [clock]
    rw [state]
    exact rescale_tip_escape sPos escapes

/-- The corner projections can force an interior contact even after a
finite displacement of the near-mirror aim. -/
theorem common_interval_via_shifted_near_or_corner {ms : Fin 4 → Mirror} {k q H K x y d₀ : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (wide : 1≤k*q)
    (yPos : 0<y) (below : y<H) (left : (-k)*y<x) (right : x<q*y)
    (offset : 0<d₀)
    (outward : x-d₀≤ObtuseDirectApexRegion.sourceCutoff k q*(2*H-y))
    (aimRate : d₀<x-(-k)*(2*H-y))
    (opposingGap : (2*H-y)*d₀<min (ms 1).startPoint.2 (ms 1).endPoint.2*
      (d₀-(x-q*(2*H-y))))
    (inside : H*x/(2*H-y)+(H-y)/(2*H-y)*d₀<q*H)
    (low : x+(H-y)*((-k)*K-x)/(K-y)<H*x/(2*H-y)+(H-y)/(2*H-y)*d₀)
    (high : H*x/(2*H-y)+(H-y)/(2*H-y)*d₀<x+(H-y)*(q*K-x)/(K-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  classical
  apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
  by_contra noFan
  obtain ⟨_,l,r⟩ := corners_of_no_fan geo (neg_neg_of_pos kPos) qPos yPos below
    (by nlinarith only [wide]) left right disjoint noFan
  have near := horizontal_interior_of_strict_bounds geo.near
    (((ObtuseCornerReduction.horizontal_closed geo.near _).mp l).1.trans_lt low)
    (high.trans_le ((ObtuseCornerReduction.horizontal_closed geo.near _).mp r).2)
  exact noFan (open_fan_via_near_at_offset geo kPos qPos wide yPos below left right
    offset outward aimRate opposingGap inside near)

#print axioms open_fan_via_near_at_offset
#print axioms common_interval_via_shifted_near_or_corner

end OMA.S_mo_286155.ObtuseNearApexEscape
