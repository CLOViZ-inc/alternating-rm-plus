void disp(const char*,const P&);
P restrictTo(P x,int dim,double m,double width){
 assert(abs(m)+width<=1&&width>0&&dim>=0&&dim<5);
 P out=err(x.r);
 int offset=dim*3;
 for(int i=0;i<Size;i++){
    int n=(id[i]>>offset)&7;
    for(int j=0;j<=n;j++){
       int k=idx[id[i]-((n-j)<<offset)];
       double s=double(bin(n,j))*x.a[i];
       for(int b=0;b<n;b++)s*=b<j?width:m;
       out.a[k]+=s;
    }
 }
 out.r=up(out.r+EPS*x.mag());return out;
}
int facesChecked=0,energyChecked=0,rateChecked=0;
void sides(P dj,P dc,P ratio){
 disp("barJ_fixed",dj);disp("barc_fixed",dc);
 assert(dj.mag()<6.e-8&&dc.mag()<3.5e-7);
 if(!part)return;
 for(int face:{0,1})for(int sign:{-1,1}){
   P a=restrictTo(face?dc:dj,face,sign*(1-11./512),11./512);
   double margin=1;
   for(int j=part*4-16;j<(part+1)*4-16;j++){
      P q=restrictTo(a,2,(2*j+1)/32.,1./32);
      margin=min(margin,(-double(sign)*q).low());
      ++facesChecked;
   }
   assert(margin>1.e-10);
   printf("edge %d %d %d %.10g\n",part,face,sign,margin);
 }
 for(int j=part*4-16;j<(part+1)*4-16;j++){
   P lower=restrictTo(1-ratio-.015*h,2,(2*j+1)/32.,1./32);
   P upper=restrictTo(ratio+.024*h-1,2,(2*j+1)/32.,1./32);
   assert(lower.low()>1.e-8&&upper.low()>1.e-8);
   ++rateChecked;
 }
}
