import Mathlib

/-!
# A271485: maximal term of the TRIP-Stern sequence of level n for the permutation triple (e,13,e)

A271485(n) is the "Maximal term of TRIP-Stern sequence of level n corresponding to permutation
triple (e,13,e)" (N. J. A. Sloane, Apr 13 2016, offset 0; data 1, 2, 3, 5, 7, 11, 16, 25, 36, 56,
81, 126, 182, 283, 409, 636, 919, 1429, 2065, 3211, ...). The entry refers to Amburg, Dasaratha,
Flapan, Garrity, Lee, Mihaila, Neumann-Chun, Peluse and Stoffregen, "Stern Sequences for a Family
of Multidimensional Continued Fractions: TRIP-Stern Sequences", arXiv:1509.05239, Conjecture 5.8,
and defines the terms by the Maple program of R. J. Mathar (Apr 16 2016), quoted from the entry:

  A271485T := proc(n) option remember; local an;
    if n = 1 then [1,1,1]
    else an := procname(floor(n/2));
      if type(n,'even') then [op(1,an)+op(3,an), op(3,an), op(2,an)]   # apply F0
      else [op(1,an), op(2,an), op(1,an)+op(3,an)] end if;              # apply F1
    end if; end proc:
  A271485 := proc(n) local a,l,nmax; a := 0;
    for l from 2^n to 2^(n+1)-1 do nmax := max(op(A271485T(l))); a := max(a,nmax) end do: a;
  end proc:

So the triple with index 1 is (1, 1, 1); the triple with index l > 1 is obtained from the triple
(x, y, z) with index floor(l/2) as (x + z, z, y) when l is even and as (x, y, x + z) when l is odd;
level n consists of the triples with indices 2^n, ..., 2^(n+1) - 1, and a(n) is the largest entry
of the triples of level n.

The conjectures of the entry, quoted verbatim (Colin Barker, Apr 16 2016):
* "a(n) = 2*a(n-2)+a(n-4)-a(n-6) for n>5."
* "G.f.: (1+x)*(1+x-x^2)*(1+x^2) / (1-2*x^2-x^4+x^6)."

Conventions: `T l` is A271485T(l) of the program (`T 0` is set to (1, 1, 1) too; it is never used,
since 2^n >= 1). The recurrence is stated in `ℤ` for every n > 5, as in the entry. The g.f. is the
ordinary one, Sum_{n>=0} a(n) x^n (offset 0), stated as an identity of formal power series over
`ℤ` after multiplying both sides by the denominator 1 - 2x^2 - x^4 + x^6 (constant coefficient 1,
so it is invertible). This is the reading of the merged statement of the sibling entry A271489
(triple (e,132,e)), with the two maps of this entry's program. The definition below reproduces
the first 23 listed terms a(0), ..., a(22) by direct computation over all triples of each level.

Source: https://oeis.org/A271485
Credit: @ZachL111
-/

namespace OMA.S_oeis_a271485

open PowerSeries

/-- The TRIP-Stern triples of the entry's program: `T 1 = (1, 1, 1)`, and `T l` is obtained from
`(x, y, z) = T (l / 2)` as `(x + z, z, y)` for even `l` and as `(x, y, x + z)` for odd `l`. -/
def T (n : ℕ) : ℕ × ℕ × ℕ :=
  if h : n ≤ 1 then (1, 1, 1)
  else
    have : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
    let t := T (n / 2)
    if n % 2 = 0 then (t.1 + t.2.2, t.2.2, t.2.1) else (t.1, t.2.1, t.1 + t.2.2)

/-- A271485(n): the largest entry of the triples of level n (indices 2^n, ..., 2^(n+1) - 1). -/
def a (n : ℕ) : ℕ :=
  (Finset.Icc (2 ^ n) (2 ^ (n + 1) - 1)).sup fun l => max (T l).1 (max (T l).2.1 (T l).2.2)

/-- Barker's conjectures: the recurrence for n > 5 and the generating function. -/
theorem main :
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * a (n - 2) + a (n - 4) - a (n - 6)) ∧
    mk (fun n => (a n : ℤ)) * (1 - 2 * X ^ 2 - X ^ 4 + X ^ 6) =
      ((1 + X) * (1 + X - X ^ 2) * (1 + X ^ 2) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a271485
