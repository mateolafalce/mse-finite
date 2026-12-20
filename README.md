# mse-finite

If `s` is a nonempty finite set and `μ` is the average of the values `x i` over `s`, then for every real `a` one has `∑ (x i - a)^2 = ∑ (x i - μ)^2 + |s| (μ - a)^2`. The extra term is nonnegative, so the average minimizes the sum of squares. To fetch Mathlib and compile the proof: `lake exe cache get` and `lake build`.
