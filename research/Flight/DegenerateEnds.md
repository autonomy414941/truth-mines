# Unmarked degenerate ends and a prescribed collar field

The regular-cylinder theorem has two limitations. There might be other degenerate horizons with no local rigidity theorem available. Even at a degenerate horizon where the generator has been extended, the commuting germ dimension on a full cylinder could be unknown. We now remove the need for regularity of the marking cylinders at **all** such inner ends.

## 1. Assumptions and a global conclusion

Use the exterior and (L) of [the main theorem](README.md), assuming the spacelike stationary splitting extends smoothly up to the compact horizon cuts with temporal differential there. Away from infinity, compactify the spatial section by adjoining these cuts. At every inner end require either a regular timelike marking cylinder cutting it off, or a stationary collar with $\rho>0$ toward the exterior of the following form:
$$
 g=2\Gamma\,du\,d\rho+\rho^2 f\,du^2+2\rho b_i\,du\,dx^i
                      +\gamma_{ij}(\rho,u,x)\,dx^i dx^j,\qquad T=\partial_u+S ,
$$
$$
 b(0)=K^\flat,\qquad f(0)=|K|^2-c\Gamma,\qquad
 \operatorname{div}_{\gamma(0)}K=0,\qquad c>0,\quad\Gamma=\Gamma(x)>0 . \tag{1}
$$
The section is compact, $S$ acts isometrically there preserving $\Gamma$, the coefficients are smooth to $\rho=0$ with flat $u$ derivatives, and $t-u$ is bounded there. Require that $\partial_\rho$ is past null. These are the normalized smooth degenerate horizon data in [Preparation](../DegenerateCollar/Preparation.md) with non-gradient one-form. The stationarity and flat jets follow from the smooth cut construction. In particular we do **not** assume that $U=\partial_u$ is Killing off the horizon at an unmarked end. The bounded time difference follows if both stationary times are smooth up to the cut, since $t-u$ is stationary.

Assume at least one of the following:

* Some regular marking cylinder carries a commuting germ independent of $T$.
* Near a stationary timelike cylinder of compact spatial section in the part retained, there is a prescribed commuting Killing field $Y$ independent of $T$ as a germ throughout a neighborhood of this cylinder.

Then a global effective circle commuting with $T$ exists. In fact **every** commuting germ on a regular mark and every member of a prescribed local system as below extends to a global commuting field. For existence of a circle in the second case it suffices to have a stationary local system of two-dimensional spaces containing $T$, in the sense of local representatives agreeing as subspaces. In particular an extended affine generator on just one rotating collar of type (1) supplies such data. Indeed at small positive levels
$$
 g^{\rho\rho}=\rho^2(|b|_{\gamma_\rho}^2-f)/\Gamma^2
             =\rho^2(c/\Gamma+O(\rho))>0 .
$$
This is a timelike cylinder even if the two known Killing fields have spacelike span on part of it.

## 2. Choice of visits

Let $d_0$ be the dimension at the outer mark of the space of commuting germs. All these germs extend globally by [End §2](../TimelikeTubes/End.md#2-a-global-extension-from-the-end), since (L) holds. Their global span $\mathfrak g_0$ has rank $d_0$ everywhere as a space of Killing jets. Use any regular inner marks as before, with the remaining inner ends of type (1) retained all the way to $\rho=0$, which itself is excluded. If the largest regular marked rank is larger than $d_0$, use exactly [Visits](Visits.md) for that rank. There is no need to introduce a separate prescribed mark in that case.

Otherwise the regular cylinders all have rank $d_0$, so the desired extension there already follows. Consider a stationary local system of commuting germs on a neighborhood of a connected timelike cylinder of compact spatial section in the retained region. If some member fails to be global, add the restrictions of $\mathfrak g_0$ to this local system. The resulting prescription has constant rank $r>d_0$ on the cylinder. Indeed the rank of the sum and that of the intersection are locally constant by the common linear jet transport. Now use this cylinder as the sole source and target, requiring the continued $r$-space to be the prescribed one at each endpoint. All arcs here and in the regular case are timelike between the selected marks, allowing a return to the same mark. A continued $r$-space cannot meet a rank-$d_0$ regular cylinder. The prescriptions at the ends of arcs define a single lift of the prescribed cylinder within $E$, denoted by $\mathcal A$. Other lifts of points of that cylinder may occur in the middle of arcs. Only the prescribed lift is an arrival target.

The constructions and compactness argument in [Visits](Visits.md) remain valid, with the following details.

1. A visit at a path endpoint can be moved to the interior by adding a short timelike path on the cylinder with the prescribed space. This gives an inverse chart about each point of $\mathcal A$ in $E$. The prescription is a continuous section there, closed over the closed cylinder since $E$ is Hausdorff. Its spatial quotient is compact.
2. For paths with endpoints moving in this cylinder, the [tube lemma](../TimelikeTubes/Deformation.md#2-tube-lemma) uses fixed representatives of this prescribed space in the terminal strips, locally in the homotopy parameter. Its proof requires regularity at the endpoints only to provide these representatives on uniform end neighborhoods. They are already supplied here. A path starting with the prescribed space ends with it throughout the deformation if it did initially. Equivalently run the proof for all $r$ initial vectors and require agreement at the other end with some basis of the prescribed space. The local tube step transports **the entire final subspace** from a continuing arc by equality in a terminal neighborhood. No unprescribed germ has to extend at that end.
3. For bounded-duration compactness, projected paths are still in compact causal diamonds. If a marked vertex approaches a path endpoint in parameter, use the prescribed end charts. The paths on short terminal times stay inside them by the speed bound, and the labels along these portions are the prescribed subspaces by transport. If the vertex parameters stay away from both ends and durations stay bounded below, use the timelike push and polygon interpolation proof unchanged, even when the projected vertex tends to the cylinder. If duration tends to zero the whole path lies in one such chart. Thus limits exist in $E$, without assuming a unique lift over cylinder points generally.

In this case use [Arrival](Arrival.md) only for arrival in $\mathcal A$. It is a timelike hypersurface of the lifted manifold with compact stationary cuts. The index comparison and the smooth support proof are intrinsic to $E$ and unchanged.

## 3. Polynomial volume and a possible source at the prescribed mark

Write $C^\circ$ for the open spatial region between the regular marks, now possibly extending to the unmarked ends. The closure after adding those horizon cuts is compact. In the prescribed case a projected geodesic hitting the prescribed cylinder on a different sheet need not stop there. The bound
$$
              1=|g(T,\ell)|\le C_2|dt(\ell)|
$$
holds on the **whole** compactified region by regularity of the spacelike splitting, even arbitrarily near an unmarked horizon. Hence the [volume argument](Volume.md) still gives
$$
 \int_{\pi_0^{-1}(C^\circ)}{\bf1}_{\{W\le R\}}\ d\widetilde\nu
              \le C_3(1+R)^{\dim D-1}. \tag{2}
$$
Launch from the prescribed lift at the terminal cut in the prescribed case. There is exactly one such initial lift, so the injection into normal initial data is valid even with additional sheets over the cylinder. No projected visit can cross a smaller regular mark. In the regular case stop at the first regular hit, as before.

There is now a possible interior mark term in (1) of [Limit](Limit.md). On $E$ across $\mathcal A$, $W$ is locally Lipschitz with a uniform bound in stationary charts about its compact section. The inequality for $\Box_g W$ on the complement therefore extends with an upper error $C_4$ times the positive induced hypersurface measure on $\mathcal A$. To see this, use a test multiplied by a cutoff zero in a strip of thickness $\epsilon$ about the mark and one outside twice that thickness. Integrate the first derivative weak formula. The cutoff error is bounded by a constant times the integral of the nonnegative test over the shrinking strip divided by $\epsilon$, with limit bounded by the claimed surface term. All constants can be uniform by compactness modulo translations. The chain rule and truncation now give
$$
 \Box_g m_\lambda\ge -C_5\lambda m_\lambda
                           -C_5\lambda\delta_{\mathcal T} , \tag{3}
$$
where $\mathcal T$ is the projected prescribed cylinder. There is only one copy of its measure. Omit this last term in the regular case.

## 4. Tightness at the degenerate ends

Normalize by $M_\lambda=\int_{C^\circ}m_\lambda\,d\nu$ as in [Limit](Limit.md). The same positive lower bound holds, using one inverse chart at a source. We must keep normalized mass from escaping into an unmarked end.

For all sufficiently small $\rho$ every visit there satisfies
$$
                             W\ge a/\rho \tag{4}
$$
for some fixed $a>0$. Indeed to reach any mark in the future it must first cross a fixed small outer collar level $\rho_0$. A future causal velocity has $\dot u\ge0$ by the orientation of $\partial_\rho$. Completing the square in the angular velocities in (1) gives
$$
    \dot\rho\le \frac{\rho^2}{2\Gamma}
                 (|b|_{\gamma_\rho}^2-f)\dot u\le C_6 \rho^2\dot u.
$$
This follows immediately for a timelike curve, which has $\dot u>0$. When $\dot u=0$ the oriented null velocity is along $-\partial_\rho$. Integrate the inequality for $-1/\rho$ to first exit. Since $t-u$ is bounded and $t$ increases throughout the travel, the future travel time alone gives (4) after decreasing the collar size. This proof does not need monotonic radial motion.

There is a stationary barrier with a uniform sign,
$$
                    \Box_g(-\log\rho)=-c/\Gamma+O(\rho).
                    \tag{5}
$$
In fact the spacetime density in (1) is $\Gamma\sqrt{\det\gamma_\rho}$. The radial flux of the logarithm with a minus sign is $-\rho\sqrt{\det\gamma_\rho}(|b|^2-f)/\Gamma$. Its radial derivative has leading term $-c\sqrt{\det\gamma_0}$. The angular flux is $\sqrt{\det\gamma_\rho}b^i$, with leading divergence zero. The $u$ derivative of $-\sqrt{\det\gamma_\rho}/\rho$ is flat by the hypotheses. Division by the density gives (5).

Take a stationary nonnegative function $\psi$ equal to $-\log\rho$ near each unmarked end and supported in the collars, disjoint from all marks. The collars are chosen with $\rho<1$. Then $\Box_g\psi\le -c_1<0$ close to the ends and is bounded everywhere. Test (3) with $\psi$ times a smooth compact time cutoff of integral one. This is justified first cutting off also at $\rho=\epsilon$. On the transition $\epsilon\le\rho\le2\epsilon$ the spatially reduced wave of the product is $O(1+|\log\epsilon|)$ by $g^{\rho\rho}=O(\rho^2)$ and $\Box_g\rho=O(\rho)$, the latter also following from (5). Time cutoff derivatives integrate to zero by stationarity. For fixed $\lambda>0$, (2)–(4) give an exponentially small tail in $1/\epsilon$ after multiplication by the transition bound. Thus
$$
 \int_{C^\circ}\Box_g\psi\,\frac{m_\lambda}{M_\lambda}\,d\nu
       \ge -C_5\lambda\int_{C^\circ}\psi\,\frac{m_\lambda}{M_\lambda}\,d\nu
       =-o(1). \tag{6}
$$
For the last equality split at $\rho=\lambda^2$. On the larger side the logarithm is $O(1+|\log\lambda|)$. On the smaller side (4) gives $W\ge a/\lambda^2$ and $|\log\rho|\le C+\log(1+W)$. Sum over integer cost intervals using (2) and $e^{-\lambda W}\le e^{-a/(2\lambda)} e^{-\lambda W/2}$. The resulting exponential beats all polynomial losses and $M_\lambda$ is bounded below.

Equation (6) keeps a fixed positive fraction of normalized mass on a compact part away from all unmarked ends. In detail, the negative bound on the inner collars and a finite upper bound on their complement imply this after rearranging. We do not need to exclude every atom of a compactified weak limit on the horizon itself.

## 5. Returning to the end

Take a subsequential probability limit on the compactification, then restrict it to the exterior. By §4 the restriction is nonzero. The collars of regular marks still have the single or zero sheet behavior of [Limit §2](Limit.md#2-a-nonzero-measure-limit), so have no boundary concentration and give the same constant extensions. Equation (3) passes to a nonnegative wave operator on the resulting stationary measure in the **open** exterior, since $\lambda/M_\lambda\to0$.

For the equality test in [Limit §2](Limit.md#2-a-nonzero-measure-limit), now also cut off at $\rho=\epsilon$ on every unmarked end. The transition contribution after integrating time is bounded by a fixed constant times the limiting spatial mass in $\epsilon\le\rho\le2\epsilon$, by $g^{\rho\rho}=O(\rho^2)$ and $\Box_g\rho=O(\rho)$. It tends to zero since the restricted spatial measure is finite on these collars. All other contributions are zero as before. Positivity then gives zero wave operator on every compact subset of $D$. The nonnegative measure continuation and return paths of [Limit §3](Limit.md#3-nonnegative-weak-waves-cannot-stay-hidden-from-the-end) contradict its nonzero mass. This rules out both a higher regular marked rank and a prescribed space containing any germ outside the global span. An independent commuting germ in the hypotheses therefore gives a global one. Apply [Continuation §4](../StationaryLimit/Continuation.md#4-obtaining-a-circle-without-fixing-an-angular-velocity) and the completeness argument there in §3 for the asserted circle.
