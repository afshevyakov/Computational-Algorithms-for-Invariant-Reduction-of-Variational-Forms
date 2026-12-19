restart;
# WS6: verification of Example 8, Section 8.6 (incompressible 2D Euler equations,
# rotation symmetry, energy conservation law, p = 0; Section 7, Remark 18).
# u1 = u, u2 = v, u3 = P; omega_hat as in eq. (7.3).
# All CHECKs must print 0 (3 numbered checkpoints).
with(DifferentialGeometry): with(JetCalculus):
# Checkpoints return residuals without stopping worksheet evaluation.
# The output must be zero before proceeding.
CheckZero:=proc(expr)
   local r;
   r:=evalDG(expr);
   if type(r, specfunc(anything, _DG)) then
      r:=map(simplify,DifferentialGeometry:-Tools:-DGinfo(r,"CoefficientSet"));
   else r:={simplify(r)}; end if;
   if andmap(z -> evalb(z=0),r) then return 0; end if;
   return r;
end proc:
# INPUTS: Example 8; velocity components u1,u2 and pressure u3.
# The Cartesian identities hold on the full jet space; the polar chart requires r>0.
K := 4:
DGsetup([t, x, y], [u1, u2, u3], J, K):
Vol := evalDG(Dt &wedge Dx &wedge Dy):
F1 := u1[1] + u1[]*u1[2] + u2[]*u1[3] + u3[2]:
F2 := u2[1] + u1[]*u2[2] + u2[]*u2[3] + u3[3]:
F3 := u1[2] + u2[3]:
Kd := (u1[]^2 + u2[]^2)/2:
omega_hat := evalDG( Kd * Dx &wedge Dy
   - u1[]*(Kd + u3[]) * Dt &wedge Dy
   + u2[]*(Kd + u3[]) * Dt &wedge Dx ):

# CHECK 1 (expect 0): the multiplier identity (8.4), d_0(omega_hat) = (u F1 + v F2 + (K+P) F3) dt^dx^dy.
# The output must be zero before proceeding.
CheckZero(evalDG( HorizontalExteriorDerivative(omega_hat)
   - (u1[]*F1 + u2[]*F2 + (Kd + u3[])*F3) * Vol ));

# Rotation generator Y = x d_y - y d_x + u d_v - v d_u + 0 d_P (prolonged to the jet space).
Ypt := evalDG( x*D_y - y*D_x + u1[]*D_u2[] - u2[]*D_u1[] ):
PY  := Prolong(Ypt, K):
# CHECK 2 (expect 0): L_Y omega_hat = 0 (hence also condition (7.1), L_Y d_0 omega_hat = 0).
# The output must be zero before proceeding.
CheckZero(evalDG( LieDerivative(PY, omega_hat) ));

# CHECK 3 (expect three zeros): the reduction -Y _| omega_hat (Section 7, vartheta_hat = 0) equals
# The output must be zero before proceeding.
# K (x dx + y dy) - (xu + yv)(K + P) dt, Example 8; in polar coordinates K r dr - w (K + P) dt.
# Hook does not accept vector fields with horizontal components on biforms
# (Dx, Dy, Dt are dual to total derivatives), so the contraction is done with
# omega_hat converted to an ordinary differential form on the jet space.

omega_form := convert(omega_hat, DGform);

red    := evalDG( -Hook(PY, omega_form) );

target := evalDG( Kd*(x*Dx + y*Dy) - (x*u1[] + y*u2[])*(Kd + u3[])*Dt );

# The output must be zero before proceeding.
CheckZero(evalDG( red - convert(target, DGform) ));

# Polar variables used in Example 8: w=x*u+y*v, s=x*v-y*u,
# x=r*cos(phi), y=r*sin(phi), r>0. Their inverse is
# u=(w*cos(phi)-s*sin(phi))/r, v=(w*sin(phi)+s*cos(phi))/r.
# Consequently K=(w^2+s^2)/(2*r^2) and x*dx+y*dy=r*dr, so the
# reduced form is K*r*dr-w*(K+P)*dt. Its quotient closure is the balance
# D_t(K*r)+D_r(w*(K+P))=0 printed in Example 8.
# Verify the energy density under the inverse polar substitution.
K_from_polar := simplify(subs(
   u1[]=(w*cos(phi)-s*sin(phi))/r,
   u2[]=(w*sin(phi)+s*cos(phi))/r, Kd), trig):
# The output must be zero before proceeding.
CheckZero(K_from_polar-(w^2+s^2)/(2*r^2));

# Use a separate jet frame for the quotient equations (r>0).
# ww=w, ss=s, pp=P now depend on t,r alone.
DGsetup([t,r],[ww,ss,pp],R,2):
K_quotient := (ww[]^2+ss[]^2)/(2*r^2):
Radial := ww[1]+ww[]*ww[2]/r-(ww[]^2+ss[]^2)/r^2+r*pp[2]:
Angular := ss[1]+ww[]*ss[2]/r:
Incompressibility := ww[2]:
# This off-shell multiplier identity proves the printed polar balance on
# rotationally invariant Euler solutions. No division by w or s is used.
# The output must be zero before proceeding.
CheckZero(TotalDiff(r*K_quotient,[1])+TotalDiff(ww[]*(K_quotient+pp[]),[2])
   -ww[]/r*Radial-ss[]/r*Angular-(K_quotient+pp[])*Incompressibility);
