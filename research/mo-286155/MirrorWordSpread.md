# How long can different launch directions follow the same mirrors?

For a fixed arrangement of disjoint segment mirrors on distinct supporting lines, consider rays from one source with launch vectors ((1,u)) and ((1,v)). Restrict the slopes to a bounded interval. If both rays hit the same first (k) mirrors in the same order, Lean gives an arrangement-dependent constant (A) with
[
(k-1)|u-v|le A.
]
The constant works for every source and every word in that slope interval. For (kge2), the slopes therefore differ by at most (A/(k-1)). No two distinct slopes from one source can share every first-hit label forever.

## Why the bound holds

Reflecting the plane at each hit unfolds the path into a straight ray. Two trajectories that share a mirror word have the same unfolding, which preserves distances. Their final contact points lie on the same finite mirror segment, so the unfolded contact points stay a bounded distance apart.

The two straight rays may take different times (t) and (t') to reach those contact points. If the difference of the unfolded points is ((d_x,d_y)), then (t(u-v)=d_y-vd_x). Both coordinates on the right remain bounded. Each flight after the first takes a positive minimum time because the closed mirrors are disjoint and the speeds are bounded. Thus increasing (k) increases (t) and forces the allowed slope difference down.

## Consequence for the obtuse case

If every direction in an open slope interval were trapped, then for any proposed finite number of mirror sequences there would be a reflection depth with more distinct sequences. The proof chooses evenly spaced slopes, follows each to that depth, and uses the angular bound to separate their words. Together with the earlier result on repeated blocks, this shows why analyzing a finite collection of periodic trajectories cannot settle whether any direction escapes.

The main Lean theorems are `MirrorWordSpread.shared_word_bound`, `MirrorWordSpread.separates_slopes`, and `MirrorWordSpread.arbitrarily_many_words`. They use actual first reflections on open mirror segments.
