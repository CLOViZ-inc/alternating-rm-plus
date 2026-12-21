// Nominal polynomial candidates, checked by direct substitution in the final inequalities.
using Five=array<P,5>;
using Metric=array<P,3>;
using Cub=array<P,4>;
P mon(int n){return var(n,0,1);}
P plug(const P&x,const Five&v,int n=0,int k=0,int rem=5){
 if(n==5)return P(x.a[idx[k]]);
 P y;
 for(int j=rem;j>=0;j--){
    if(j!=rem)y=y*v[n];
    y=y+plug(x,v,n+1,k+(j<<(3*n)),rem-j);
 }
 return y;
}
P der(const P&x,int dim){
 P z;
 for(int i=1;i<Size;i++){
  int j=(id[i]>>(3*dim))&7;
  if(j)z.a[idx[id[i]-(1<<(3*dim))]]=j*x.a[i];
 }
 return z;
}
P atCenter(P f,P p,P q){
 return plug(f,{mon(0),mon(1),mon(2),p,q}).strip();
}
P energy(P x,P y,Metric g,Cub k){
 return x*x*g[0]+x*y*g[1]+y*y*g[2]+x*x*x*k[0]+x*x*y*k[1]+x*y*y*k[2]+y*y*y*k[3];
}
P monomial(P x,P y,int n){
 P z(1);for(int j=0;j<3;j++)z=z*(j<n?y:x);
 return z;
}
void checkTube(P dj,P dc,P du,P dv,P dh){
 constexpr double rx=.00015,ry=.00022;
 P a=mon(0),b=mon(1),l=mon(2),u=mon(3),v=mon(4);
 P da=2*dj*inv(.00255*(root(par_r*par_r+2*dj)+par_r));
 P aa=a+da,bb=b+dc*inv(P(.00078)),ll=l+dh*inv(P(.006756));
 P U=du+.001452260085*da+rx*u,V=dv+.0114*dh+ry*v;
 Five after{aa,bb,ll,P(0),P(0)};
 P f,g;
 for(int t=0;t<9;t++){
    P x=atCenter(U-plug(f,after),f*(1/rx),g*(1/ry));
    P y=atCenter(V-plug(g,after),f*(1/rx),g*(1/ry));
    f=(f+.5*x-2.85*y).strip();g=(g+8.4*x+.5*y).strip();
 }
 disp("center_u",f);disp("center_v",g);
 P X=U-plug(f,after),Y=V-plug(g,after);
 auto df=[&](P z,int dim){return (atCenter(der(z,dim),f*(1/rx),g*(1/ry))*(1/(dim==3?rx:ry))).strip();};
 P m=df(X,3),n=df(X,4),o=df(Y,3),p=df(Y,4);
 Metric G{(5*o).strip(),(5*(p-m)).strip(),(-5*n).strip()};
 for(auto&k:G)disp("G",k);
 // Cubic correction from the linear rotation and second derivatives.
 P x=rx*u-f,y=ry*v-g;
 auto nominal=[&](P t){return t.strip();};
 P F0=energy(X,Y,G,{})-energy(x,y,G,{});
 P B[4][5];
 for(int j=0;j<4;j++){
    for(int i=0;i<5;i++){
       P A=i==4?-F0:monomial(m*u+n*v,o*u+p*v,i)-monomial(u,v,i);
       for(int k=1;k<=j;k++)A=der(A,4)*(1./k);
       for(int k=1;k<=3-j;k++)A=der(A,3)*(1./k);
       B[j][i]=atCenter(A,f*(1/rx),g*(1/ry));
       if(i==4)B[j][i]=nominal(B[j][i]*(1/(pow(rx,3-j)*pow(ry,j))));
    }
 }
 for(int i=0;i<4;i++){
    P z=B[i][i];assert(abs(z.mid())>1.e-9);
    // Only the proposed coefficients are generated here.
    P r(1/z.mid());for(int k=0;k<4;k++)r=(r*(2-z*r)).strip();
    for(int j=0;j<5;j++)B[i][j]=nominal(B[i][j]*r);
    for(int l0=0;l0<4;l0++)if(l0!=i){P t=B[l0][i];for(int j=0;j<5;j++)B[l0][j]=nominal(B[l0][j]-t*B[i][j]);}
 }
 Cub K,K1;Metric G1;
 for(int i=0;i<4;i++){K[i]=B[i][4].strip();K1[i]=plug(K[i],after);disp("K3",K[i]);}
 for(int i=0;i<3;i++)G1[i]=plug(G[i],after);
 // A single polynomial chart, independent of the h bin. Its coefficients are frozen.
 static array<P,9> chart;
 array<P,9> fields{f,g,G[0],G[1],G[2],K[0],K[1],K[2],K[3]};
 if(part==0)chart=fields;
 for(int i=0;i<9;i++){
    assert(fields[i].r==0);
    for(int j=0;j<Size;j++)assert(chart[i].a[j]==fields[i].a[j]&&(!(id[j]>>9)||fields[i].a[j]==0));
 }
 if(part==0){
   FILE* file=fopen("chart.txt","w"); assert(file);
   for(int j=0;j<Size;j++)if(!(id[j]>>9)){
     fprintf(file,"%d %d %d",id[j]&7,(id[j]>>3)&7,(id[j]>>6)&7);
     for(auto &v:fields)fprintf(file," %a",v.a[j]);
     fprintf(file,"\n");
   }
   assert(!ferror(file)&&fclose(file)==0);
 }
 assert(f.mag()<.0000261&&g.mag()<.0000093);
 assert(G[0].low()>1.594&&G[0].high()<1.75&&G[1].mag()<.0423&&G[2].low()>.5408&&G[2].high()<.595);
 assert(K[0].mag()<16.3&&K[1].mag()<.21&&K[2].mag()<16.6&&K[3].mag()<.263);
 assert(X.mag()<.0003&&Y.mag()<.0004);
 for(int lb=part;lb<=part;lb++){
   double ratio=-1;
   for(int j=0;j<4;j++){
      auto cut=[&](const P&z){return restrictTo(restrictTo(z,2,(2*lb-7)/8.,.125),0,(2*j-3)/4.,.25);};
      Metric R,R1;Cub Q,Q1;
      for(int k=0;k<3;k++){R[k]=cut(G[k]);R1[k]=cut(G1[k]);}
      for(int k=0;k<4;k++){Q[k]=cut(K[k]);Q1[k]=cut(K1[k]);}
      auto en=energy(cut(x),cut(y),R,Q);
      auto en1=energy(cut(X),cut(Y),R1,Q1);
      auto dm=en1-en+cut(.098+.007*a)*cut(h)*(en-P(.00015)*P(.00015));
      
      ratio=max(ratio,dm.high());
      if(lb>0){assert(dm.high() < -1.e-14);++energyChecked;}
   }
   printf("bin %d worst %.9g\n",lb,ratio);
 }
}
