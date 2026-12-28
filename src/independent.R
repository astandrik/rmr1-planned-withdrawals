# Second implementation for the primary female results. Base R and SQLite CLI.
# Input raw age dates and digitized coordinates, independent of the Python parser.
args <- commandArgs(trailingOnly=TRUE)
stopifnot(length(args)==3L)
f <- function(file) file.path(args[2],file)
result <- function(file) file.path(args[3],file)
sql <- function(q) {
  b <- normalizePath(file.path(args[1],"mouse_study.db"))
  h <- system2("sqlite3",c("-safe","-init","/dev/null","-readonly","-csv","-header",
                          shQuote(b),shQuote(q)),stdout=TRUE)
  read.csv(text=h,na.strings=c("","NA"))
}
rr <- sql("SELECT EarTag,Sex,Group_Number,Cohort_id,DOB,DOD
           FROM MouseData WHERE Group_Number IN (1,2) ORDER BY EarTag")
gr <- sql("SELECT EarTag,Date FROM GripStrength GROUP BY EarTag,Date
           HAVING count(*)=3 AND count(distinct ValueIndex)=3 AND min(ValueIndex)=1
           AND max(ValueIndex)=3 AND min(Value)>0")
rr$days <- as.numeric(as.Date(rr$DOD)-as.Date(rr$DOB))
gr$day <- as.numeric(as.Date(gr$Date)-as.Date(rr$DOB[match(gr$EarTag,rr$EarTag)]))
rr$lower <- rr$flag <- 0
for (i in seq_len(nrow(rr))) {
  g <- gr$day[gr$EarTag==rr$EarTag[i]]
  lim <- if(is.na(rr$days[i])) Inf else rr$days[i]
  rr$lower[i] <- max(c(580,g[g<lim]))
  rr$flag[i] <- any(g>lim)
}
stopifnot(nrow(rr)==202,all(rr$lower[is.na(rr$days)]>1000),
          identical(rr$EarTag[rr$flag==1],c(5009L,5077L,5149L,5167L)))
rr$label <- paste0(rr$Sex,rr$Group_Number)
rr$lo <- ifelse(!is.na(rr$days)&!rr$flag, rr$days,rr$lower)
rr$hi <- ifelse(!is.na(rr$days)&!rr$flag, rr$days,1296)
nd <- function(x) pmin(420,pmax(0,x-580))
d <- rr[rr$Cohort_id==1,]
dated <- ifelse(is.na(d$days),1296,d$days)
raw <- tapply(nd(dated),d$label,sum)
alive <- tapply(dated>1000,d$label,sum)
stopifnot(all(raw==c(10740,15724,14794,16279)),all(alive==c(2,15,13,14)))
cat("BASELINE\n");print(rbind(raw,alive))
female <- function(g) d[d$label==paste0('F',g),]
fixed <- sort(female(1)$days)
z <- female(2)
add <- sort(420-nd(fixed),decreasing=TRUE)
loose <- sum(nd(z$lo))
skeptical <- sum(nd(z$days)[!is.na(z$days)&z$flag==0])
stopifnot(loose==15423,skeptical==13901)
cat("RAW SENSITIVITY\n")
print(c(registry=(raw[2]-raw[1])/50,loss=(loose-raw[1]-sum(head(add,12)))/50,
      first_violation=which(raw[1]+cumsum(add)>=loose)[1],
      first_count_violation=sum(z$lo>1000)-alive[1]))
# Independent four-ordinate certificate, allowing an unknown graph rule above the floor.
x <- read.csv(f("segments.csv"),stringsAsFactors=FALSE)
v <- x[x$id%in%paste0("FK",c("05","12","14","16")),]
a <- c(687,813,867,931)
u <- c(84,52,28,13)
stopifnot(all(580+(v$x_mid-117.5+5)*600/1243+1<=a),
          all((881.5-v$y+5)*100<=783*u))
seen <- sapply(a,function(t)sum(fixed<=t))
minReq <- ((100-u)*38+99)%/%100
cap <- seen-minReq
earliest <- integer(0)
for (i in seq_along(fixed)){
  if(length(earliest)<12 && all(length(earliest)<cap[fixed[i]<=a]))
    earliest <- c(earliest,fixed[i])
}
ceilingW <- raw[1]+sum(pmax(0,1000-earliest))
stopifnot(all(cap==c(0,4,8,10)),ceilingW==13101,loose-ceilingW==2322,skeptical-ceilingW==800)
cat("ONE-SIDED CERTIFICATE\n");print(earliest)
print(c(full=(loose-ceilingW)/50,exclude_five=(skeptical-ceilingW)/50))
# Direct integer-combination enumeration in each block. For the dated populations
# no exit is strictly inside any of the pre-H reading windows.
joint <- read.csv(result("joint.csv"),stringsAsFactors=FALSE)
cc <- read.csv(result("components.csv"),stringsAsFactors=FALSE)
cases <- read.csv(result("cases.csv"),stringsAsFactors=FALSE)
for (g in 1:2) {
  sex <- female(g)
  X <- sort(sex$days[!is.na(sex$days) & sex$days<=1000])
  group <- if(g==1)"None" else "Rapamycin"
  key <- paste0('F',g,'.dated.A.base.0.free.oct.hit')
  z1 <- x[x$sex=='F' & x$series==group & x$confidence=='A',]
  a0 <- 580+floor((z1$x_mid-119.5)*600/1243)
  b0 <- 580+ceiling((z1$x_mid-115.5)*600/1243)
  accepted <- function(m)lapply(z1$y,function(y) (0:m)[abs(783*(0:m)-m*(y-98.5))<=3*m])
  den <- (38:50)[sapply(38:50,function(q)all(lengths(accepted(q))>0))]
  stopifnot(identical(den,38L))
  required <- accepted(38)
  stopifnot(all(lengths(required)==1))
  required <- unlist(required)
  # For F1, k >= D(H)-12. For F2, two exit records must survive past
  # the last box, hence two of three undated rows are unavailable for the
  # first post-H reading. Three fixed dates and at most one blank can count.
  k <- length(X)-12
  if(g==2){
    after <- sort(na.omit(sex$days[sex$days>1000]))
    stopifnot(max(after)<min(a0[length(a0)]),tail(required,1)==36)
    j <- min(which(a0>1000))
    k <- max(k,required[j]-sum(after<=b0[j])-(sum(is.na(sex$days))-2))
    stopifnot(k==24)
  }
  ok <- a0<=1000
  stopifnot(all(b0[ok]<=1000))
  cuts <- c(0,sapply(a0[ok],function(q)sum(X<=q)),length(X))
  stopifnot(all(sapply(b0[ok],function(q)sum(X<=q))==cuts[2:(length(cuts)-1)]))
  need <- c(0,required[ok],k)
  pool <- matrix(integer(),1,0)
  for(j in seq_along(diff(cuts))) {
    size <- diff(cuts)[j]
    missing <- size-diff(need)[j]
    if(missing==0) next
    block <- X[cuts[j]+seq_len(size)]
    options <- unique(t(combn(block,missing)))
    pool <- cbind(pool[rep(seq_len(nrow(pool)),each=nrow(options)),,drop=FALSE],
                  options[rep(seq_len(nrow(options)),nrow(pool)),,drop=FALSE])
  }
  # Every enumerated prefix extends. Suffix is independent of the within-prefix
  # identities. Exhibit one explicitly, including the deadline for all exclusions.
  if(g==1){
    tailTimes <- sort(na.omit(sex$days[sex$days>1000]))
    keep <- tailTimes
  }else{
    tailTimes <- sort(c(after,1012,1200,1200))
    keep <- tailTimes[-which.max(tailTimes<=1167 & tailTimes>1084)]
  }
  stopifnot(length(keep)+k==38,ncol(pool)+length(tailTimes)-length(keep)==12)
  for(q in which(!ok)) stopifnot(k+sum(keep<=a0[q])==required[q])
  h <- nrow(pool)
  high <- sum(nd(X))+(50-length(X))*420 + rowSums(1000-pool)
  slices <- joint[joint$case==key,]
  stopifnot(nrow(slices)==ncol(pool)+1)
  hist <- unique(high)
  expected <- cc[cc$case==key,]
  stopifnot(nrow(expected)>0,expected$components[expected$delta==0]==h)
  for(i in seq_len(nrow(slices))) {
    s <- slices$s[i];e <- 50-k-s
    low <- high-rowSums(1000-pool[,seq_len(e),drop=FALSE])
    stopifnot(min(low)==slices$lo[i],max(high)==slices$hi[i])
    # No connectivity assumption. Overlay every integer interval explicitly.
    tab <- tabulate(low+1,21002)-tabulate(high+2,21002)
    support <- which(cumsum(tab)>0)-1
    parts <- strsplit(strsplit(slices$runs[i],"|",fixed=TRUE)[[1]],":",fixed=TRUE)
    values <- unlist(lapply(parts,function(q)seq.int(as.integer(q[1]),as.integer(q[2]))))
    stopifnot(identical(as.integer(support),as.integer(values)))
  }
  dates <- sort(unique(X))
  counts <- sapply(head(dates,-1),function(day)rowSums(pool<=day))
  for(j in seq_len(nrow(expected))) {
    y <- counts[,diff(dates)>expected$delta[j],drop=FALSE]
    components <- if(ncol(y)==0)1L else nrow(unique(y))
    stopifnot(components==expected$components[j])
  }
  cat(key,h,"prefixes,",length(hist),"top totals,",nrow(slices),"conditional supports OK\n")
}
cat("PASS independent R / SQLite\n")
