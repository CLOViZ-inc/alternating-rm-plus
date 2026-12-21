// Read the 56 coefficients in the order exported by transport.
void bridge(P U,P C1,P g,P j,Four K){
 ifstream in("chart.txt");assert(in);
 P h0=var(2,.00168995,.00000006);
 P a=.0027*mon(0)*inv(P(.00255)),b=.00098*mon(1)*inv(P(.00078)),l=h0*inv(P(.006756))-1;
 P v[9];int count=0;
 for(int i=0;i<Size;i++)if(deg[i]<=5&&id[i]<512){
   Row row(in);int n[3];
   for(int k=0;k<3;k++){n[k]=(id[i]>>(3*k))&7;row.key(n[k]);}
   P m=power(a,n[0])*power(b,n[1])*power(l,n[2]);
   for(int k=0;k<9;k++)v[k]=v[k]+row.number()*m;
   row.end();count++;
 }
 assert(count==56);done(in);
 P du=v[0]-.001452260085*a+.00153769*mon(0)-U+.136*h0*h0;
 P dv=v[1]-C1*h0;
 show("entry-u",du);show("entry-v",dv);
 show("metric-g",v[2]-g);show("metric-j",v[4]-j);show("metric-mixed",v[3]-(2.985+.148*mon(0))*h0);
 assert(du.mag()<7e-9&&dv.mag()<4e-9&&(v[2]-g).mag()<.00017&&(v[4]-j).mag()<.00008);
 assert((v[3]-(2.985+.148*mon(0))*h0).mag()<.000014);
 for(int k=0;k<4;k++)assert((v[5+k]-K[k]).mag()<.15);
}
