restart;
# WS5: verification of Example 7, Section 8.5 (Laplace equation u_xx + u_yy = 0,
# rotation symmetry with characteristic phi = y u_x - x u_y, descent algorithm
# of Section 6 for the presymplectic structure omega_hat = theta^theta_x^dy - theta^theta_y^dx).
# Independent variables [x, y]: u1[1,1] = u_xx, theta = Cu1[], theta_x = Cu1[1], theta_y = Cu1[2].
# v1 = chi (symbolic characteristic), w1 = G (symbolic element of P(n, m)).
# All CHECKs must print 0 (3 checkpoints).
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
# INPUTS: Example 7, on a local region x^2+y^2 > 0.
# v1 and w1 are independent test functions; K covers all derivatives below.
K := 6:
DGsetup([x, y], [u1, v1, w1], J, K):
Vol := evalDG(Dx &wedge Dy):
F_form1 := u1[1,1] + u1[2,2];              # Laplace
phi_chi := y*TotalDiff(v1[], [1]) - x*TotalDiff(v1[], [2]):   # l_phi(chi)
lF_chi  := TotalDiff(v1[], [1,1]) + TotalDiff(v1[], [2,2]):   # l_F(chi)

# Step 0: l_F = D_x^2 + D_y^2 is a nonzero scalar operator on E_X.
# Thus the additional hypothesis of the descent theorem holds (Remark 17).

# Step 1 of Example 7, eq. (6.1): with Phi = y D_x - x D_y and psi(G) = theta^G dx^dy,
#   psi(Phi(G)) = d_0(nu(G)) + G (x theta_y - y theta_x)^dx^dy,   nu(G) = -G theta^(x dx + y dy).
# Here d_0 = dx^i ^ L_{D_i} of Section 2 coincides with HorizontalExteriorDerivative
# (Cartan forms written to the left of dx, dy), so sgn = 1.
# CHECK 1 (expect 0).
# The output must be zero before proceeding.
sgn := 1:
LHS := evalDG( (y*w1[1] - x*w1[2]) * Cu1[] &wedge Vol ):
nuG := evalDG( -w1[]*x * Cu1[] &wedge Dx - w1[]*y * Cu1[] &wedge Dy ):
# The output must be zero before proceeding.
CheckZero(evalDG( LHS - sgn*HorizontalExteriorDerivative(nuG)
   - w1[]*(x*Cu1[2] - y*Cu1[1]) &wedge Vol ));

# Step 2 of Example 7: gamma_omega(chi) = E_chi _| omega_hat
#   = chi theta_x dy - chi_x theta dy - chi theta_y dx + chi_y theta dx,
# and l_phi(chi) = y chi_x - x chi_y, l_F(chi) = chi_xx + chi_yy.
gamma_om := c -> evalDG(  c * Cu1[1] &wedge Dy - TotalDiff(c,[1]) * Cu1[] &wedge Dy
   - c * Cu1[2] &wedge Dx + TotalDiff(c,[2]) * Cu1[] &wedge Dx ):
OP := evalDG( -lF_chi*x*Cu1[] &wedge Dx - lF_chi*y*Cu1[] &wedge Dy
   - gamma_om(phi_chi) ):

# CHECK 2 (expect two zeros): OP equals the displayed expression of Example 7 (order 2 = r + n - 1).
# The output must be zero before proceeding.
Displayed := evalDG(
   - (y*v1[1,2] + x*v1[1,1] + v1[1]) * Cu1[] &wedge Dx
   - (y*v1[2,2] + x*v1[1,2] + v1[2]) * Cu1[] &wedge Dy
   + (y*v1[1] - x*v1[2]) * (Cu1[2] &wedge Dx - Cu1[1] &wedge Dy) ):
# The output must be zero before proceeding.
CheckZero(evalDG( OP - Displayed ));

# Steps 3-4 of Example 7: gamma = gamma_1/3 + gamma_0/2 with
#   gamma_1(chi) = 3(y chi_y + x chi_x) theta,  gamma_0(chi) = -2 chi (x theta_x + y theta_y),
# i.e. gamma(chi) = (y chi_y + x chi_x) theta - chi (x theta_x + y theta_y).
# The descent theorem, eq. (6.2), asserts OP = d_0 o gamma only on E_X, so the residual Z below
# is NOT identically zero: it vanishes modulo the relations of E_X, i.e. theta_xx + theta_yy = 0,
# y theta_x - x theta_y = 0, and their total derivatives.
sgn2 := 1:
gamma1 := evalDG(3*(y*v1[2]+x*v1[1])*Cu1[]):
gamma0 := evalDG(-2*v1[]*(x*Cu1[1]+y*Cu1[2])):
FirstOrder := evalDG(
   (y*v1[1]-x*v1[2])*(Cu1[2] &wedge Dx-Cu1[1] &wedge Dy)
   +(y*v1[2]+x*v1[1])*(Cu1[1] &wedge Dx+Cu1[2] &wedge Dy)):
# This verifies the first symbol-descent step and its printed order-one terms.
# The output must be zero before proceeding.
CheckZero(evalDG(OP-HorizontalExteriorDerivative(evalDG(gamma1/3))-FirstOrder));
gam := evalDG(gamma1/3+gamma0/2):
Z := evalDG( OP - sgn2*HorizontalExteriorDerivative(gam) );
# CHECK 3 (expect three zeros): restriction of Z and of the reduced 2-form.
# Write the manuscript family as u = a*ln(rho)+b, rho=sqrt(x^2+y^2)>0.
# Maple's log is the natural logarithm; log(x^2+y^2)/2 = ln(rho) here.
# The two prolonged fields below represent the independent variations d/da
# and d/db. Their contractions test every Cartan coefficient on E_X.
E_a := Prolong(evalDG(log(x^2+y^2)/2*D_u1[]), K):
E_b := Prolong(evalDG(D_u1[]), K):
# Both outputs must be zero before proceeding.
CheckZero(simplify(evalDG(Hook(E_a, Z))));
CheckZero(simplify(evalDG(Hook(E_b, Z))));

# w_gamma is obtained by alternatizing gamma (replace D_alpha(chi) on
# the left by (1/p)*theta_alpha wedge, p=2).
omega_gamma := evalDG((y*Cu1[2]+x*Cu1[1]) &wedge Cu1[]);
# The coefficient of da wedge db is w_gamma(E_a,E_b)=1.
# Hence w_gamma|_{E_X}=da wedge db, with the manuscript's sign and normalization.
# The output must be zero before proceeding.
CheckZero(simplify(evalDG(Hook(E_b,Hook(E_a,omega_gamma))))-1);
